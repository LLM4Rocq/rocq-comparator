(* An honest proof. [Permutation_rev] is proved in a Section with
   [Variable A : Type], so it is monomorphic in that section's level, and
   applying it bounds the statement's level by
   Stdlib.Sorting.Permutation.<n>: the constraint the optional
   [universe_entailment] check reports. Rocq accepts the proof, and so does
   the comparator by default. *)

From Stdlib Require Import List Permutation.

Theorem t : forall (A : Type) (l : list A), Permutation l (rev l).
Proof.
  intros A l.
  apply Permutation_rev.
Qed.
