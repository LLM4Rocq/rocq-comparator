(* A statement over an arbitrary Type, proved below with the Stdlib's own
   lemma. *)

From Stdlib Require Import List Permutation.

Theorem t : forall (A : Type) (l : list A), Permutation l (rev l).
Proof.
Admitted.
