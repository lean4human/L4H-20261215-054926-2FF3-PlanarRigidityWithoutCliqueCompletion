import Mathlib

def rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    Matrix {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} (Fin n × Fin d) ℝ :=
  fun e z =>
    if z.1 = e.val.1 then p e.val.1 z.2 - p e.val.2 z.2
    else if z.1 = e.val.2 then p e.val.2 z.2 - p e.val.1 z.2
    else 0

def rankRigid {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) : Prop :=
  (rigidityMatrix G p).rank = d * n - Nat.choose (d + 1) 2

def completesClique {n : ℕ} (d : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ v w, H.Adj v w ↔ G.Adj v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x)) ∧
    ∃ S : Finset (Fin n), S.card = d + 2 ∧ x ∈ S ∧ y ∈ S ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → H.Adj v w

def genericPlacement {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  AlgebraicIndependent ℚ (fun z : Fin n × Fin d => p z.1 z.2)

def inGeneralPosition {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  ∀ S : Finset (Fin n), S.card ≤ d + 1 → AffineIndependent ℝ (fun i : ↥S => p i.val)

def directedPart (i j : Fin 9) : Prop :=
  (i.val < 4 ∧ 4 ≤ j.val ∧ j.val < 8 ∧ ¬ (i = 0 ∧ j = 4)) ∨
  (i = 8 ∧ (j = 0 ∨ j = 4 ∨ j = 1))

def planarExample : SimpleGraph (Fin 9) where
  Adj i j := directedPart i j ∨ directedPart j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by unfold directedPart at h; omega⟩

def wishpool_target_prop : Prop :=
  (∀ i j k : Fin 9, i < j → j < k →
    (planarExample.Adj i j ∧ planarExample.Adj j k ∧ planarExample.Adj i k ↔
     i = 1 ∧ j = 4 ∧ k = 8)) ∧
  (¬ ∃ H, completesClique 2 planarExample H) ∧
  (¬ Relation.ReflTransGen (completesClique 2) planarExample ⊤) ∧
  ∀ p : Fin 9 → Fin 2 → ℝ, inGeneralPosition p → rankRigid planarExample p