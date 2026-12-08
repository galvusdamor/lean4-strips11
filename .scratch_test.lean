import Strips11.Residual
example (α : Type) (l : List α) (n : ℕ) (h : n < l.length) :
    l.take (n+1) = l.take n ++ [l[n]'h] := by
  exact List.take_add_one
example (α : Type) (l : List α) (n : ℕ) (h : n < l.length) :
    (run (V := Fin 1) ) = 0 := by sorry
