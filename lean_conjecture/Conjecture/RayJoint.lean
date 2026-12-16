import Conjecture.RayTest

namespace Conjecture.RayJoint

theorem zero_transfer (b : Nat → Nat → Nat)
    (law : ∀ t j, b t (j+1) = (b t j+b (t+1) j)%2)
    (k A J : Nat) (hz : ∀ t, t < k → b (A+t) J=0) :
    ∀ j, j < k → b A (J+j)=0 := by
  induction k generalizing A J with
  | zero => intro j hj; omega
  | succ k ih =>
    have hn : ∀ t, t < k → b (A+t) (J+1)=0 := by
      intro t ht
      rw [law, hz t (by omega), show A+t+1=A+(t+1) by omega,
        hz (t+1) (by omega)]
    intro j hj
    cases j with
    | zero => simpa using hz 0 (by omega)
    | succ j =>
      have h := ih A (J+1) hn j (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h

theorem zero_equivalence (b : Nat → Nat → Nat)
    (cap : ∀ t j, b t j ≤ 1)
    (law : ∀ t j, b (t+1) j = (b t j+b t (j+1))%2)
    (k A J : Nat) :
    (∀ t, t < k → b (A+t) J=0) ↔ (∀ j, j < k → b A (J+j)=0) := by
  have inverse : ∀ t j, b t (j+1) = (b t j+b (t+1) j)%2 := by
    intro t j
    have h := law t j
    have h₁ := cap t j
    have h₂ := cap t (j+1)
    omega
  constructor
  · exact zero_transfer b inverse k A J
  · intro hz
    exact zero_transfer (fun j t => b t j) (fun j t => law t j) k J A hz

theorem prime_zero_equivalence (k A : Nat) :
    (∀ t, t < k → h (A+t) 0 % 2=0) ↔
    (∀ j, j < k → h A j % 2=0) := by
  have law : ∀ t j, h (t+1) j%2 = (h t j%2+h t (j+1)%2)%2 := by
    intro t j
    change absDiff (h t j) (h t (j+1))%2 = _
    unfold absDiff
    omega
  simpa using zero_equivalence (fun t j => h t j%2)
    (fun t j => by omega) law k A 0

theorem prefix_equivalence (b c : Nat → Nat → Nat)
    (bc : ∀ t j, b t j ≤ 1) (cc : ∀ t j, c t j ≤ 1)
    (bl : ∀ t j, b (t+1) j = (b t j+b t (j+1))%2)
    (cl : ∀ t j, c (t+1) j = (c t j+c t (j+1))%2)
    (k A J : Nat) :
    (∀ t, t < k → b (A+t) J=c (A+t) J) ↔
    (∀ j, j < k → b A (J+j)=c A (J+j)) := by
  let e := fun t j => (b t j+c t j)%2
  have ec : ∀ t j, e t j ≤ 1 := by intro t j; dsimp [e]; omega
  have el : ∀ t j, e (t+1) j=(e t j+e t (j+1))%2 := by
    intro t j
    have hb := bl t j
    have hc := cl t j
    dsimp [e]
    omega
  have eqz : ∀ t j, e t j=0 ↔ b t j=c t j := by
    intro t j
    have hb := bc t j
    have hc := cc t j
    dsimp [e]
    omega
  have main := zero_equivalence e ec el k A J
  simp only [eqz] at main
  exact main

end Conjecture.RayJoint
