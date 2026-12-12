import Mathlib

def wishpool_target_prop : Prop :=
  let prefixReversal (degree length : ℕ) (length_le : length ≤ degree) :
      Equiv.Perm (Fin degree) :=
    let reverse : Fin degree → Fin degree := fun position =>
      if inside : position.val < length then
        ⟨length - 1 - position.val, by omega⟩
      else position
    have reverse_inside (position : Fin degree) (inside : position.val < length) :
        (reverse position).val = length - 1 - position.val := by
      simp [reverse, inside]
    have reverse_outside (position : Fin degree) (outside : ¬ position.val < length) :
        reverse position = position := by
      simp [reverse, outside]
    have reverse_involutive : Function.Involutive reverse := by
      intro position
      by_cases inside : position.val < length
      · have reversed_value := reverse_inside position inside
        have reversed_inside : (reverse position).val < length := by omega
        apply Fin.ext
        rw [reverse_inside (reverse position) reversed_inside, reversed_value]
        omega
      · simp only [reverse_outside position inside]
    { toFun := reverse
      invFun := reverse
      left_inv := reverse_involutive
      right_inv := reverse_involutive }
  let generates (degree middle shortest : ℕ) (middle_le : middle ≤ degree)
      (shortest_le : shortest ≤ degree) : Prop :=
    Subgroup.closure
      ({prefixReversal degree degree (Nat.le_refl degree),
        prefixReversal degree middle middle_le,
        prefixReversal degree shortest shortest_le} : Set (Equiv.Perm (Fin degree))) = ⊤
  ∀ (n m k : ℕ), 2 ≤ k → ∀ (hkm : k < m) (hmn : m < n),
    generates n m k (by omega) (by omega) →
    generates (n + 4) (m + 4) (k + 4) (by omega) (by omega)
