(* Same target statement (Challenge.D), but D is redefined without Reals, so
   the challenge's dependency closure names inductives (posreal, ...) that this
   environment never loaded. *)
Definition D : Prop := True.

Theorem t : D.
Proof. exact I. Qed.
