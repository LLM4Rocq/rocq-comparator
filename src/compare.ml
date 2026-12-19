(* Statement and dependency-closure comparison (DESIGN.md section 5).

   Terms are compared structurally, modulo a bijective renaming of the
   universe levels that are local to the library under comparison (a solution
   that declares an extra Type-using definition shifts every later anonymous
   level name). *)

open Names

type ren = (Univ.Level.t * Univ.Level.t) list ref

(* --- universe levels modulo a bijection --- *)

let local_level ~(top : DirPath.t) (l : Univ.Level.t) =
  match Univ.Level.name l with
  | None -> false
  | Some g ->
    let dp, _, _ = Univ.UGlobal.repr g in
    DirPath.equal dp top

let level_eq ~top (ren : ren) (a : Univ.Level.t) (b : Univ.Level.t) =
  if Univ.Level.is_set a || Univ.Level.is_set b then Univ.Level.equal a b
  else
    match (Univ.Level.var_index a, Univ.Level.var_index b) with
    | Some i, Some j -> Int.equal i j
    | Some _, None | None, Some _ -> false
    | None, None ->
      let la = local_level ~top a and lb = local_level ~top b in
      if la && lb then (
        match List.find_opt (fun (x, _) -> Univ.Level.equal x a) !ren with
        | Some (_, y) -> Univ.Level.equal y b
        | None ->
          if List.exists (fun (_, y) -> Univ.Level.equal y b) !ren then false
          else (ren := (a, b) :: !ren; true))
      else if (not la) && not lb then Univ.Level.equal a b
      else false

let universe_eq ~top ren (u : Univ.Universe.t) (v : Univ.Universe.t) =
  let lu = Univ.Universe.repr u and lv = Univ.Universe.repr v in
  List.length lu = List.length lv
  && List.for_all2 (fun (l1, n1) (l2, n2) -> Int.equal n1 n2 && level_eq ~top ren l1 l2) lu lv

let sort_eq ~top ren (s1 : Sorts.t) (s2 : Sorts.t) =
  match (s1, s2) with
  | Sorts.SProp, Sorts.SProp | Sorts.Prop, Sorts.Prop | Sorts.Set, Sorts.Set -> true
  | Sorts.Type u, Sorts.Type v -> universe_eq ~top ren u v
  | Sorts.QSort (q1, u), Sorts.QSort (q2, v) ->
    Sorts.QVar.equal q1 q2 && universe_eq ~top ren u v
  | (Sorts.SProp | Sorts.Prop | Sorts.Set | Sorts.Type _ | Sorts.QSort _), _ -> false

let instance_eq ~top ren _ (i1 : UVars.Instance.t) (i2 : UVars.Instance.t) =
  let q1, l1 = UVars.Instance.to_array i1 and q2, l2 = UVars.Instance.to_array i2 in
  Array.length q1 = Array.length q2
  && Array.length l1 = Array.length l2
  && (let ok = ref true in
      Array.iteri (fun i q -> if not (Sorts.Quality.equal q q2.(i)) then ok := false) q1;
      Array.iteri (fun i l -> if not (level_eq ~top ren l l2.(i)) then ok := false) l1;
      !ok)

let rec cmp ~top ~ren nargs c1 c2 =
  Constr.compare_head_gen (instance_eq ~top ren) (sort_eq ~top ren)
    (fun _ _ -> false)
    (cmp ~top ~ren) nargs c1 c2

let eq_constr_mod_univ ~top ~ren c1 c2 = cmp ~top ~ren 0 c1 c2

(* --- universe declarations --- *)

let eq_abstract_context a1 a2 =
  let (qs1, us1) = UVars.AbstractContext.size a1 and (qs2, us2) = UVars.AbstractContext.size a2 in
  Int.equal qs1 qs2 && Int.equal us1 us2
  &&
  let c1 = UVars.AbstractContext.repr a1 and c2 = UVars.AbstractContext.repr a2 in
  Univ.UnivConstraints.equal (UVars.UContext.univ_constraints c1) (UVars.UContext.univ_constraints c2)
  && Sorts.ElimConstraints.equal
       (UVars.UContext.elim_constraints c1) (UVars.UContext.elim_constraints c2)

let eq_univs (u1 : Declarations.universes) (u2 : Declarations.universes) =
  match (u1, u2) with
  | Declarations.Monomorphic, Declarations.Monomorphic -> true
  | Declarations.Polymorphic a1, Declarations.Polymorphic a2 -> eq_abstract_context a1 a2
  | (Declarations.Monomorphic | Declarations.Polymorphic _), _ -> false

(* --- typing flags: only the safety-relevant ones --- *)

let eq_safety_flags (f1 : Declarations.typing_flags) (f2 : Declarations.typing_flags) =
  f1.Declarations.check_guarded = f2.Declarations.check_guarded
  && f1.Declarations.check_positive = f2.Declarations.check_positive
  && f1.Declarations.check_universes = f2.Declarations.check_universes
  && f1.Declarations.allow_uip = f2.Declarations.allow_uip
  && f1.Declarations.impredicative_set = f2.Declarations.impredicative_set
  && f1.Declarations.indices_matter = f2.Declarations.indices_matter
  && f1.Declarations.sprop_allowed = f2.Declarations.sprop_allowed

let kind_name (cb : Declarations.constant_body) =
  match cb.Declarations.const_body with
  | Declarations.Undef _ -> "Undef"
  | Declarations.Def _ -> "Def"
  | Declarations.OpaqueDef _ -> "OpaqueDef"
  | Declarations.Primitive _ -> "Primitive"
  | Declarations.Symbol _ -> "Symbol"

let same_kind a b = String.equal (kind_name a) (kind_name b)

(* --- contexts --- *)

let eq_rel_context ~top ~ren (c1 : Constr.rel_context) (c2 : Constr.rel_context) =
  List.length c1 = List.length c2
  && List.for_all2
       (fun d1 d2 ->
          let _, b1, t1 = Context.Rel.Declaration.to_tuple d1 in
          let _, b2, t2 = Context.Rel.Declaration.to_tuple d2 in
          eq_constr_mod_univ ~top ~ren t1 t2
          && match (b1, b2) with
          | None, None -> true
          | Some x, Some y -> eq_constr_mod_univ ~top ~ren x y
          | _ -> false)
       c1 c2

(* --- inductives --- *)

let eq_record ~top ~ren (r1 : Declarations.record_info) (r2 : Declarations.record_info) =
  match (r1, r2) with
  | Declarations.NotRecord, Declarations.NotRecord -> true
  | Declarations.FakeRecord, Declarations.FakeRecord -> true
  | ( Declarations.PrimRecord { id = id1; projections = pr1; tys = ty1; _ },
      Declarations.PrimRecord { id = id2; projections = pr2; tys = ty2; _ } ) ->
    Id.equal id1 id2
    && Array.length pr1 = Array.length pr2
    && Array.for_all2 Id.equal pr1 pr2
    && Array.length ty1 = Array.length ty2
    && Array.for_all2 (eq_constr_mod_univ ~top ~ren) ty1 ty2
  | (Declarations.NotRecord | Declarations.FakeRecord | Declarations.PrimRecord _), _ -> false

let eq_squash (s1 : Declarations.squash_info option) (s2 : Declarations.squash_info option) =
  match (s1, s2) with
  | None, None -> true
  | Some Declarations.AlwaysSquashed, Some Declarations.AlwaysSquashed -> true
  | Some (Declarations.SometimesSquashed q1), Some (Declarations.SometimesSquashed q2) ->
    Sorts.Quality.Set.equal q1 q2
  | _ -> false

let eq_template (t1 : Declarations.template_universes option)
    (t2 : Declarations.template_universes option) =
  match (t1, t2) with
  | None, None -> true
  | Some a, Some b ->
    List.length a.Declarations.template_param_arguments
    = List.length b.Declarations.template_param_arguments
    && eq_abstract_context a.Declarations.template_context b.Declarations.template_context
  | _ -> false

let eq_variance (v1 : UVars.Variance.t array option) (v2 : UVars.Variance.t array option) =
  match (v1, v2) with
  | None, None -> true
  | Some a, Some b -> Array.length a = Array.length b && Array.for_all2 ( = ) a b
  | _ -> false

let eq_one_ind ~top ~ren (p1 : Declarations.one_inductive_body)
    (p2 : Declarations.one_inductive_body) =
  Id.equal p1.Declarations.mind_typename p2.Declarations.mind_typename
  && eq_rel_context ~top ~ren p1.Declarations.mind_arity_ctxt p2.Declarations.mind_arity_ctxt
  && eq_constr_mod_univ ~top ~ren p1.Declarations.mind_user_arity p2.Declarations.mind_user_arity
  && sort_eq ~top ren p1.Declarations.mind_sort p2.Declarations.mind_sort
  && eq_record ~top ~ren p1.Declarations.mind_record p2.Declarations.mind_record
  && Array.length p1.Declarations.mind_consnames = Array.length p2.Declarations.mind_consnames
  && Array.for_all2 Id.equal p1.Declarations.mind_consnames p2.Declarations.mind_consnames
  && Array.length p1.Declarations.mind_user_lc = Array.length p2.Declarations.mind_user_lc
  && Array.for_all2 (eq_constr_mod_univ ~top ~ren) p1.Declarations.mind_user_lc
       p2.Declarations.mind_user_lc
  && Int.equal p1.Declarations.mind_nrealargs p2.Declarations.mind_nrealargs
  && Int.equal p1.Declarations.mind_nrealdecls p2.Declarations.mind_nrealdecls
  && eq_squash p1.Declarations.mind_squashed p2.Declarations.mind_squashed
  && p1.Declarations.mind_relevance = p2.Declarations.mind_relevance

let eq_mind ~top ~ren (m1 : Declarations.mutual_inductive_body)
    (m2 : Declarations.mutual_inductive_body) =
  m1.Declarations.mind_finite = m2.Declarations.mind_finite
  && Array.length m1.Declarations.mind_packets = Array.length m2.Declarations.mind_packets
  && Int.equal m1.Declarations.mind_nparams m2.Declarations.mind_nparams
  && Int.equal m1.Declarations.mind_nparams_rec m2.Declarations.mind_nparams_rec
  && eq_rel_context ~top ~ren m1.Declarations.mind_params_ctxt m2.Declarations.mind_params_ctxt
  && eq_univs m1.Declarations.mind_universes m2.Declarations.mind_universes
  && eq_template m1.Declarations.mind_template m2.Declarations.mind_template
  && eq_variance m1.Declarations.mind_variance m2.Declarations.mind_variance
  && m1.Declarations.mind_private = m2.Declarations.mind_private
  && m1.Declarations.mind_hyps = []
  && m2.Declarations.mind_hyps = []
  && eq_safety_flags m1.Declarations.mind_typing_flags m2.Declarations.mind_typing_flags
  && Array.for_all2 (eq_one_ind ~top ~ren) m1.Declarations.mind_packets m2.Declarations.mind_packets

(* --- user names vs canonical names --- *)

(* [Environ.lookup_constant] is keyed by the USER kernel name (Cmap_env is
   built on Constant.UserOrd), while terms compare constants by their
   CANONICAL name (Constr's comparison uses Constant.CanOrd) -- and the kernel
   object a name denotes is the canonical one. [Include] and module aliases
   create a constant whose user name is the one the challenge used but whose
   canonical name is some M.f: looking it up by user name in the solution
   silently hands us a *different* kernel object, so every equality we then
   check is about the wrong constant.

   After each lookup we therefore re-resolve the user name through the
   solution's own delta resolver ([Global.constant_of_delta_kn]) and require
   the canonical names to agree. *)

let canonical_alias_const (c : Constant.t) : string option =
  match Global.constant_of_delta_kn (Constant.user c) with
  | c' when Constant.CanOrd.equal c c' -> None
  | c' -> Some (KerName.to_string (Constant.canonical c'))
  | exception _ ->
    (* no resolver entry at all: treat it as "cannot be shown to be the same
       object" rather than as success *)
    Some "an unresolvable kernel name"

let canonical_alias_mind (m : MutInd.t) : string option =
  match Global.mind_of_delta_kn (MutInd.user m) with
  | m' when MutInd.CanOrd.equal m m' -> None
  | m' -> Some (KerName.to_string (MutInd.canonical m'))
  | exception _ -> Some "an unresolvable kernel name"

let alias_detail name canonical =
  name ^ " is an alias of " ^ canonical ^ " in the solution"

(* --- universe entailment (optional, off by default) ------------------------

   Comparing the statements up to the level bijection [ren] is not enough: the
   solution can keep the statement's levels and instead add *constraints* on
   them, proving a strictly weaker theorem. The textbook case is a monomorphic
   [Theorem foo : forall (A : Type@{u}), ...] whose proof bounds [u] by the
   level of a Required library (Rocq 9.2 declares every fresh level strictly
   above [Set], so [u] itself cannot be unified with [Set]) -- afterwards [foo]
   only holds for types below that bound, and nothing in the term comparison
   notices. The extra constraint can also merge two of the statement's own
   levels, which makes a statement such as
   [forall (A : Type), exists (B : Type), A = B] trivial.

   Rocq accepts all of these (it is how a monomorphic [Type] is elaborated),
   and so does rocqchk. This check is therefore stricter than Rocq, and it only
   runs when the config sets [universe_entailment]: honest proofs trip it too
   (a Stdlib lemma proved in a [Section] with [Variable A : Type] bounds the
   statement's level by that section's level), and its cost grows quickly with
   the universe graph (seconds and gigabytes with mathcomp). A challenge whose
   statement's meaning depends on its universe levels can instead be stated
   universe polymorphic: its constraints are then part of the declaration and
   are compared exactly by [eq_univs], whatever this option says.

   We ask the kernel, via [UGraph.constraints_for ~kept], for the solution's
   constraints among the levels we care about, and require each to hold in the
   challenge graph too. [kept] is the statement's local levels (mapped through
   [ren]), [Set], and *every non-local level* -- the extra bound can be by any
   level of any loaded library, and it appears only in the solution's proof,
   not in the statement, so we cannot know in advance which one; keeping them
   all is safe because a constraint between two non-local levels comes from the
   shared libraries and holds in both graphs (so it is never reported), while a
   constraint from a statement level to a non-local one is exactly the attack.
   [constraints_for] transitively closes over the levels it drops (the
   solution's own internal levels), so those need not be kept. This replaces a
   hand-rolled graph reachability with the library's own constraint
   projection. *)

let op_str = function
  | Univ.UnivConstraint.Lt -> "<"
  | Univ.UnivConstraint.Le -> "<="
  | Univ.UnivConstraint.Eq -> "="

let check_universe_entailment ~(top : DirPath.t)
    ~(ren : (Univ.Level.t * Univ.Level.t) list)
    ~(challenge : UGraph.t) ~(solution : UGraph.t)
    (report : Univ.Level.t -> string -> Univ.Level.t -> unit) : unit =
  let pairs = ren in
  (* mapped statement levels (solution side) + Set + every non-local level *)
  let kept =
    Univ.Level.Set.fold
      (fun l s -> if local_level ~top l then s else Univ.Level.Set.add l s)
      (UGraph.domain solution)
      (List.fold_left (fun s (_, b) -> Univ.Level.Set.add b s)
         (Univ.Level.Set.singleton Univ.Level.set) pairs)
  in
  if Univ.Level.Set.cardinal kept < 2 then ()
  else begin
    (* a solution level -> its challenge-side name: Set and non-local levels
       keep their name, a mapped local level takes its challenge twin, and a
       level the solution alone introduced has no name (skipped -- but such
       levels are not in [kept], so [constraints_for] never yields one). *)
    let to_challenge (w : Univ.Level.t) : Univ.Level.t option =
      if Univ.Level.is_set w then Some w
      else
        match List.find_opt (fun (_, b) -> Univ.Level.equal b w) pairs with
        | Some (a, _) -> Some a
        | None -> if local_level ~top w then None else Some w
    in
    let known = UGraph.domain challenge in
    let is_stmt_local l = List.exists (fun (_, b) -> Univ.Level.equal b l) pairs in
    Univ.UnivConstraints.iter
      (fun (l, k, r) ->
         (* Only constraints that touch one of the statement's OWN levels can
            weaken the statement. A constraint purely between library levels
            comes from the extra libraries the solution loaded (which the
            challenge, being minimal, need not have) and says nothing about the
            statement -- skip it. *)
         if is_stmt_local l || is_stmt_local r then
           match (to_challenge l, to_challenge r) with
           | Some lc, Some rc ->
             (* a constraint the challenge cannot even express (a level it does
                not know) is, a fortiori, not entailed by it: report it *)
             let entailed =
               Univ.Level.Set.mem lc known && Univ.Level.Set.mem rc known
               && UGraph.check_constraint challenge (lc, k, rc)
             in
             if not entailed then report lc (op_str k) rc
           | _ -> ())
      (UGraph.constraints_for ~kept solution)
  end

(* --- the check --- *)

let unchecked name = { Verdict.name; status = "unchecked"; assumptions = []; target_detail = None }

(* --- globals the solution never loaded ---------------------------------------

   The challenge's terms may name constants and inductives from a library the
   solution never [Require]s (a solution restated with another library, say).
   Such a name cannot be found in the solution environment at all, and
   [Environ.lookup_mind] does not raise [Not_found] for it: it raises an
   *anomaly*, which used to escape as [internal_error] (exit 2, "nothing was
   judged") instead of a rejection. Every lookup of a challenge name in the
   solution environment must therefore test membership first; this helper also
   names those globals, so the verdict can say why the statements differ. *)

let mind_present env (m : MutInd.t) = Environ.mem_mind m env

(* The globals of [c] absent from [env], in order of first occurrence, each
   once, at most [limit] of them. *)
let missing_globals ?(limit = 5) env (c : Constr.t) : string list =
  let seen = Hashtbl.create 17 and acc = ref [] in
  let note key present =
    if (not (Hashtbl.mem seen key)) && not present then begin
      Hashtbl.add seen key (); acc := key :: !acc
    end
  in
  let note_const k = note (Constant.to_string k) (Environ.mem_constant k env) in
  let note_mind m = note (MutInd.to_string m) (mind_present env m) in
  let rec scan t =
    (match Constr.kind t with
     | Constr.Const (k, _) -> note_const k
     | Constr.Ind ((m, _), _) | Constr.Construct (((m, _), _), _) -> note_mind m
     | Constr.Proj (p, _, _) ->
       note_mind (Projection.mind p); note_const (Projection.constant p)
     | Constr.Case (ci, _, _, _, _, _, _) -> note_mind (fst ci.Constr.ci_ind)
     | _ -> ());
    Constr.iter scan t
  in
  scan c;
  List.filteri (fun i _ -> i < limit) (List.rev !acc)

let missing_hint env c =
  match missing_globals env c with
  | [] -> None
  | l ->
    Some (Printf.sprintf "the challenge's statement uses %s, which the solution never loads"
            (String.concat ", " l))

(* Both statements for the verdict: their pretty forms and, when those coincide
   (a difference in universes or kernel names is invisible to the printer), the
   kernel-level forms as well. *)
let type_diff_detail env (challenge : Constr.t) (solution : Constr.t) =
  let sigma = Evd.from_env env in
  let pp c = try Pp.string_of_ppcmds (Printer.pr_lconstr_env env sigma c) with _ -> "<unprintable>" in
  let dbg c = try Pp.string_of_ppcmds (Constr.debug_print c) with _ -> "<unprintable>" in
  let pc = pp challenge and ps = pp solution in
  let base = Printf.sprintf "type differs from the challenge\n  challenge: %s\n  solution:  %s" pc ps in
  if String.equal pc ps then
    base ^ Printf.sprintf "\n  (identical when printed: the difference is in universes or kernel names)\n  challenge: %s\n  solution:  %s" (dbg challenge) (dbg solution)
  else base

let check_targets ?(universe_entailment = false) (spec : Spec.t) (env_s : Environ.env) :
  Verdict.target_report list * (Verdict.reason * string) option =
  let top = spec.Spec.top in
  let target_kns = List.map (fun (t : Spec.target) -> t.Spec.kn) spec.Spec.targets in
  (* A target is compared as a target (statement + universes only): never
     compare its body, and for a definition hole never compare its kind. *)
  let is_target c = List.exists (Constant.CanOrd.equal c) target_kns in
  (* A constant the challenge itself declares without a body is allowed to
     change kind in the solution (proving it is strictly stronger than leaning
     on it), so its kind and body are not compared -- everything else about it
     still is. *)
  let is_challenge_axiom c =
    List.exists (fun (a, _) -> Constant.CanOrd.equal c a) spec.Spec.challenge_axioms
  in
  let ren : ren = ref [] in
  let error = ref None in
  let set r d = match !error with Some _ -> () | None -> error := Some (r, d) in
  let reports =
    List.map
      (fun (t : Spec.target) ->
         match Environ.lookup_constant_opt t.Spec.kn env_s with
         | None ->
           set Verdict.Target_not_found (t.Spec.name ^ ": not defined in the solution");
           { (unchecked t.Spec.name) with status = "missing" }
         | Some cb -> (
           match canonical_alias_const t.Spec.kn with
           | Some canon ->
             let d = alias_detail t.Spec.name canon in
             set Verdict.Statement_mismatch d;
             { (unchecked t.Spec.name) with status = "mismatch"; target_detail = Some d }
           | None -> (
             match cb.Declarations.const_body with
             | Declarations.Undef _ ->
               set Verdict.Not_proved (t.Spec.name ^ ": admitted (no proof term)");
               { (unchecked t.Spec.name) with status = "not_proved" }
             | Declarations.Symbol _ | Declarations.Primitive _ ->
               set Verdict.Kind_mismatch (t.Spec.name ^ ": declared as a symbol or primitive");
               { (unchecked t.Spec.name) with status = "kind_mismatch" }
             | Declarations.Def _ | Declarations.OpaqueDef _ ->
               if not (eq_constr_mod_univ ~top ~ren t.Spec.typ cb.Declarations.const_type) then begin
                 let hint = missing_hint env_s t.Spec.typ in
                 let suffix fmt = match hint with None -> "" | Some h -> Printf.sprintf fmt h in
                 set Verdict.Statement_mismatch
                   (t.Spec.name ^ ": the solution's statement differs from the challenge's"
                    ^ suffix " (%s)");
                 { (unchecked t.Spec.name) with status = "mismatch";
                   target_detail =
                     Some (type_diff_detail env_s t.Spec.typ cb.Declarations.const_type
                           ^ suffix "\n  (%s)") }
               end
               else if not (eq_univs t.Spec.univs cb.Declarations.const_universes) then begin
                 set Verdict.Statement_mismatch (t.Spec.name ^ ": universe declaration differs");
                 { (unchecked t.Spec.name) with status = "mismatch";
                   target_detail = Some "universe declaration differs" }
               end
               else { (unchecked t.Spec.name) with status = "proved" })))
      spec.Spec.targets
  in
  (* dependency closure *)
  let check_const ~local (e : Spec.const_entry) =
    if is_target e.Spec.c then ()
    else
    let axiom = is_challenge_axiom e.Spec.c in
    match Environ.lookup_constant_opt e.Spec.c env_s with
    | None ->
      set Verdict.Dependency_mismatch
        (Constant.to_string e.Spec.c ^ ": missing from the solution environment")
    | Some cb ->
      match canonical_alias_const e.Spec.c with
      | Some canon ->
        set Verdict.Dependency_mismatch (alias_detail (Constant.to_string e.Spec.c) canon)
      | None ->
      if (not axiom) && not (same_kind e.Spec.cb cb) then
        set Verdict.Dependency_mismatch
          (Constant.to_string e.Spec.c ^ ": kind differs (" ^ kind_name e.Spec.cb ^ " vs "
           ^ kind_name cb ^ ")")
      else if not (eq_constr_mod_univ ~top ~ren e.Spec.cb.Declarations.const_type
                     cb.Declarations.const_type) then
        set Verdict.Dependency_mismatch (Constant.to_string e.Spec.c ^ ": type differs")
      else if not (eq_univs e.Spec.cb.Declarations.const_universes
                     cb.Declarations.const_universes) then
        set Verdict.Dependency_mismatch
          (Constant.to_string e.Spec.c ^ ": universe declaration differs")
      else if local
              && not (eq_safety_flags e.Spec.cb.Declarations.const_typing_flags
                        cb.Declarations.const_typing_flags) then
        set Verdict.Unsafe_flags
          (Constant.to_string e.Spec.c ^ ": typing flags differ from the challenge's")
      else if axiom then
        (* the kind rule for a challenge axiom, checked once, below *)
        ()
      else
        match (e.Spec.body, Spec.force_body cb) with
        | None, None -> ()
        | Some b1, Some b2 ->
          if not (eq_constr_mod_univ ~top ~ren b1 b2) then
            set Verdict.Dependency_mismatch (Constant.to_string e.Spec.c ^ ": body differs")
        | Some _, None | None, Some _ ->
          set Verdict.Dependency_mismatch (Constant.to_string e.Spec.c ^ ": body presence differs")
  in
  let check_ind ~local (e : Spec.ind_entry) =
    ignore local;
    (* not [match lookup_mind ... with exception Not_found]: for an absent name
       [lookup_mind] raises an anomaly, not [Not_found] (see [mind_present]) *)
    if not (mind_present env_s e.Spec.m) then
      set Verdict.Dependency_mismatch
        (MutInd.to_string e.Spec.m
         ^ ": missing from the solution environment (the solution never loads it)")
    else
      let mb = Environ.lookup_mind e.Spec.m env_s in
      match canonical_alias_mind e.Spec.m with
      | Some canon ->
        set Verdict.Dependency_mismatch (alias_detail (MutInd.to_string e.Spec.m) canon)
      | None ->
        if not (eq_mind ~top ~ren e.Spec.mb mb) then
          set Verdict.Dependency_mismatch
            (MutInd.to_string e.Spec.m ^ ": inductive declaration differs from the challenge's")
  in
  List.iter (check_const ~local:true) spec.Spec.local_consts;
  List.iter (check_ind ~local:true) spec.Spec.local_inds;
  List.iter (check_const ~local:false) spec.Spec.external_consts;
  List.iter (check_ind ~local:false) spec.Spec.external_inds;
  (* permitted axioms must still be axioms with the same statement *)
  List.iter
    (fun (c, ty) ->
       match Environ.lookup_constant_opt c env_s with
       | None -> ()
       | Some cb -> (
         match canonical_alias_const c with
         | Some canon ->
           set Verdict.Dependency_mismatch (alias_detail (Constant.to_string c) canon)
         | None -> (
           match cb.Declarations.const_body with
           | Declarations.Undef _ ->
             if not (eq_constr_mod_univ ~top ~ren ty cb.Declarations.const_type) then
               set Verdict.Dependency_mismatch
                 (Constant.to_string c ^ ": permitted axiom restated differently")
           | Declarations.Def _ | Declarations.OpaqueDef _ | Declarations.Primitive _
           | Declarations.Symbol _ ->
             set Verdict.Dependency_mismatch
               (Constant.to_string c ^ ": permitted axiom redefined in the solution"))))
    spec.Spec.permitted_present;
  (* The challenge's own axioms and admitted helpers: the solution must keep
     the *statement* the challenge gave them, but -- unlike a permitted axiom
     from the config -- it may discharge one, so Def and OpaqueDef are fine
     next to Undef. Anything else (a primitive, a rewrite rule symbol, or a
     constant that disappeared) is not. *)
  List.iter
    (fun (c, ty) ->
       match Environ.lookup_constant_opt c env_s with
       | None ->
         set Verdict.Dependency_mismatch
           (Constant.to_string c ^ ": the challenge declares it, the solution does not")
       | Some cb -> (
         match canonical_alias_const c with
         | Some canon ->
           set Verdict.Dependency_mismatch (alias_detail (Constant.to_string c) canon)
         | None -> (
           match cb.Declarations.const_body with
           | Declarations.Undef _ | Declarations.Def _ | Declarations.OpaqueDef _ ->
             (* the typing flags of every local constant are checked wholesale
                by Envcheck, so only the statement matters here *)
             if not (eq_constr_mod_univ ~top ~ren ty cb.Declarations.const_type) then
               set Verdict.Dependency_mismatch
                 (Constant.to_string c
                  ^ ": the solution gives the challenge's assumption a different statement")
           | Declarations.Primitive _ | Declarations.Symbol _ ->
             set Verdict.Dependency_mismatch
               (Constant.to_string c
                ^ ": the solution turns the challenge's assumption into a primitive or symbol"))))
    spec.Spec.challenge_axioms;
  (* on request, the solution may not have proved the statement under extra
     universe constraints (see check_universe_entailment above) *)
  if universe_entailment then
    check_universe_entailment ~top ~ren:!ren ~challenge:spec.Spec.graph
      ~solution:(Global.universes ())
      (fun a op b ->
         set Verdict.Statement_mismatch
           ("the solution needs the extra universe constraint " ^ Univ.Level.to_string a ^ " "
            ^ op ^ " " ^ Univ.Level.to_string b));
  (reports, !error)

let check ?universe_entailment (spec : Spec.t) (env_s : Environ.env) :
  (Verdict.target_report list, Verdict.reason * string) result =
  match check_targets ?universe_entailment spec env_s with
  | reports, None -> Result.Ok reports
  | _, Some e -> Result.Error e
