Require Import Reals.

Definition D : Prop := forall e : posreal, (0 < e)%R.

Theorem t : D.
Admitted.
