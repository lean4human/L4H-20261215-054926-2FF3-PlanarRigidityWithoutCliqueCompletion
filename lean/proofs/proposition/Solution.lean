import Target

local instance (i j : Fin 9) : Decidable (planarExample.Adj i j) := by
  change Decidable (directedPart i j ∨ directedPart j i)
  unfold directedPart
  infer_instance

theorem planarExample_unique_triangle :
    ∀ i j k : Fin 9, i < j → j < k →
    (planarExample.Adj i j ∧ planarExample.Adj j k ∧ planarExample.Adj i k ↔
      i = 1 ∧ j = 4 ∧ k = 8) := by decide +kernel

private theorem noCompletionPair :
    ∀ x y z w : Fin 9, x ≠ y → ¬ planarExample.Adj x y → z ≠ w →
      planarExample.Adj x z → planarExample.Adj x w →
      planarExample.Adj y z → planarExample.Adj y w → ¬ planarExample.Adj z w := by
  intro x
  fin_cases x <;> decide +kernel

theorem planarExample_no_completion : ¬ ∃ H, completesClique 2 planarExample H := by
  rintro ⟨H, x, y, hxy, hn, hAdj, S, hS, hx, hy, hClique⟩
  have hx' : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
  let T := (S.erase y).erase x
  have hT : 1 < T.card := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hx', Finset.card_erase_of_mem hy, hS]
    decide
  obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp hT
  have hparts (a : Fin 9) (ha : a ∈ T) : a ∈ S ∧ a ≠ x ∧ a ≠ y := by
    obtain ⟨hax, hay, haS⟩ := Finset.mem_erase.mp ha |>.imp_right Finset.mem_erase.mp
    exact ⟨haS, hax, hay⟩
  obtain ⟨hzS, hzx, hzy⟩ := hparts z hz
  obtain ⟨hwS, hwx, hwy⟩ := hparts w hw
  have hkeep (u v : Fin 9) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
      (hpair : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
      planarExample.Adj u v :=
    ((hAdj u v).mp (hClique u hu v hv hne)).resolve_right hpair
  have haz := hkeep x z hx hzS hzx.symm (by aesop)
  have haw := hkeep x w hx hwS hwx.symm (by aesop)
  have hbz := hkeep y z hy hzS hzy.symm (by aesop)
  have hbw := hkeep y w hy hwS hwy.symm (by aesop)
  have hab := hkeep z w hzS hwS hzw (by aesop)
  exact noCompletionPair x y z w hxy hn hzw haz haw hbz hbw hab

theorem planarExample_not_saturated :
    ¬ Relation.ReflTransGen (completesClique 2) planarExample ⊤ := by
  intro h
  cases Relation.ReflTransGen.cases_head_iff.mp h with
  | inl he =>
    have h01 : (⊤ : SimpleGraph (Fin 9)).Adj 0 1 := by decide
    have hh : planarExample.Adj 0 1 := he.symm ▸ h01
    exact (by decide : ¬ planarExample.Adj 0 1) hh
  | inr hs =>
    obtain ⟨H, hH, _⟩ := hs
    exact planarExample_no_completion ⟨H, hH⟩


open scoped BigOperators Matrix

private def det2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

private theorem noncollinear {p : Fin 9 → Fin 2 → ℝ} (hp : inGeneralPosition p)
    {a b c : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det2 (p b - p a) (p c - p a) ≠ 0 := by
  let vertices : Fin 3 → Fin 9 := ![a, b, c]
  have hv : Function.Injective vertices := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [vertices]
  let S := Finset.univ.map ⟨vertices, hv⟩
  have hS : S.card ≤ 3 := by simp [S]
  let index : Fin 3 ↪ ↥S :=
    ⟨fun i => ⟨vertices i, by simp [S]⟩, fun _ _ h => hv (congrArg Subtype.val h)⟩
  have hAff : AffineIndependent ℝ (p ∘ vertices) :=
    (hp S hS).comp_embedding index
  intro hdet
  change (p b 0 - p a 0) * (p c 1 - p a 1) -
    (p b 1 - p a 1) * (p c 0 - p a 0) = 0 at hdet
  have hcoord (k : Fin 2) (hk : p b k - p a k ≠ 0) : False := by
    let w : Fin 3 → ℝ :=
      ![(p b k - p a k) - (p c k - p a k), p c k - p a k, -(p b k - p a k)]
    have hsum : ∑ i, w i = 0 := by simp [Fin.sum_univ_succ, w]
    have hzero : Finset.univ.weightedVSub (p ∘ vertices) w = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum
        ((p ∘ vertices) 0)]
      ext l
      fin_cases k <;> fin_cases l <;>
        simp [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_succ, w, vertices] <;>
        linarith only [hdet]
    have h2 := (affineIndependent_iff_of_fintype ℝ _).mp hAff w hsum hzero 2
    apply hk
    simp [w] at h2
    linarith only [h2]
  apply hab
  apply hAff.injective.ne (show (0 : Fin 3) ≠ 1 by decide) |>.elim
  change p a = p b
  ext k
  have h := not_ne_iff.mp (fun hk => hcoord k hk)
  linarith

private def motionEquation (p v : Fin 9 → Fin 2 → ℝ) (i j : Fin 9) : ℝ :=
  (p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)

private theorem motionEquation_symm (p v : Fin 9 → Fin 2 → ℝ) (i j : Fin 9) :
    motionEquation p v i j = motionEquation p v j i := by
  unfold motionEquation
  ring

private theorem vanish_of_two_edges {p v : Fin 9 → Fin 2 → ℝ}
    {i a b : Fin 9} (hd : det2 (p a - p i) (p b - p i) ≠ 0)
    (ha : v a = 0) (hb : v b = 0) (hA : motionEquation p v i a = 0)
    (hB : motionEquation p v i b = 0) : v i = 0 := by
  unfold motionEquation at hA hB
  simp only [ha, hb, Pi.zero_apply, sub_zero] at hA hB
  ext k
  change v i k = 0
  have hproduct : det2 (p a - p i) (p b - p i) * v i k = 0 := by
    fin_cases k
    · change ((p a 0 - p i 0) * (p b 1 - p i 1) -
        (p a 1 - p i 1) * (p b 0 - p i 0)) * v i 0 = 0
      linear_combination (p i 1 - p b 1) * hA - (p i 1 - p a 1) * hB
    · change ((p a 0 - p i 0) * (p b 1 - p i 1) -
        (p a 1 - p i 1) * (p b 0 - p i 0)) * v i 1 = 0
      linear_combination (p i 0 - p a 0) * hB - (p i 0 - p b 0) * hA
  exact (mul_eq_zero.mp hproduct).resolve_left hd

-- Normalize the affine dependence on each part at its first vertex.
private theorem affineWeights {p : Fin 9 → Fin 2 → ℝ} (hp : inGeneralPosition p)
    (f : Fin 4 → Fin 9) (hf : Function.Injective f) :
    ∃ w : Fin 4 → ℝ, w 0 = 1 ∧ (∑ i, w i) = 0 ∧ ∀ k, (∑ i, w i * p (f i) k) = 0 := by
  let u := p (f 2) - p (f 1)
  let v := p (f 3) - p (f 1)
  let x := p (f 0) - p (f 1)
  let D := det2 u v
  have hD : D ≠ 0 := noncollinear hp (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
  let a := det2 x v / D
  let b := det2 u x / D
  have ha : a * D = det2 x v := div_mul_cancel₀ _ hD
  have hb : b * D = det2 u x := div_mul_cancel₀ _ hD
  let w : Fin 4 → ℝ := ![1, a + b - 1, -a, -b]
  refine ⟨w, rfl, ?_, ?_⟩
  · simp [Fin.sum_univ_succ, w]
    ring
  · intro k
    have hprod : (∑ i, w i * p (f i) k) * D = 0 := by
      simp only [Fin.sum_univ_succ, w, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero, one_mul, neg_mul]
      fin_cases k
      · change (p (f 0) 0 + ((a + b - 1) * p (f 1) 0 +
            (-(a * p (f 2) 0) + -(b * p (f 3) 0)))) * D = 0
        dsimp [D, det2, u, v, x] at ha hb ⊢
        linear_combination -(p (f 2) 0 - p (f 1) 0) * ha - (p (f 3) 0 - p (f 1) 0) * hb
      · change (p (f 0) 1 + ((a + b - 1) * p (f 1) 1 +
            (-(a * p (f 2) 1) + -(b * p (f 3) 1)))) * D = 0
        dsimp [D, det2, u, v, x] at ha hb ⊢
        linear_combination -(p (f 2) 1 - p (f 1) 1) * ha - (p (f 3) 1 - p (f 1) 1) * hb
    exact (mul_eq_zero.mp hprod).resolve_right hD

private theorem sum_product_differences {ι : Type*} [Fintype ι] (w y v : ι → ℝ)
    (hw : ∑ j, w j = 0) (hy : ∑ j, w j * y j = 0) (x u : ℝ) :
    (∑ j, w j * ((x - y j) * (u - v j))) =
      -(x * ∑ j, w j * v j) + ∑ j, w j * (y j * v j) := by
  have h (j : ι) : w j * ((x - y j) * (u - v j)) =
      x * u * w j - x * (w j * v j) - u * (w j * y j) + w j * (y j * v j) := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hy]
  ring

private theorem stressIdentity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a x u : ι → ℝ) (b y v : κ → ℝ)
    (ha : ∑ i, a i = 0) (hx : ∑ i, a i * x i = 0)
    (hb : ∑ j, b j = 0) (hy : ∑ j, b j * y j = 0) :
    (∑ i, ∑ j, (a i * b j) * ((x i - y j) * (u i - v j))) = 0 := by
  let U := ∑ j, b j * v j
  let V := ∑ j, b j * (y j * v j)
  have row (i : ι) : (∑ j, (a i * b j) * ((x i - y j) * (u i - v j))) =
      -(a i * x i) * U + a i * V := by
    simp_rw [mul_assoc (a i), ← Finset.mul_sum]
    rw [sum_product_differences b y v hb hy]
    change a i * (-(x i * U) + V) = _
    ring
  simp only [row, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib, ha, hx,
    neg_zero, zero_mul, add_zero]

private def leftVertex (i : Fin 4) : Fin 9 := i.castAdd 5

private def rightVertex (j : Fin 4) : Fin 9 := ⟨4 + j.val, by omega⟩

private theorem leftVertex_injective : Function.Injective leftVertex := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 9 => x.val) h

private theorem rightVertex_injective : Function.Injective rightVertex := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 4 + i.val = 4 + j.val at hv
  omega

-- The product of the two affine dependences forces the missing edge equation.
private theorem complete_missing_edge {p v : Fin 9 → Fin 2 → ℝ} (hp : inGeneralPosition p)
    (h : ∀ i j, planarExample.Adj i j → motionEquation p v i j = 0) :
    motionEquation p v 0 4 = 0 := by
  obtain ⟨a, ha0, ha, hpa⟩ := affineWeights hp leftVertex leftVertex_injective
  obtain ⟨b, hb0, hb, hpb⟩ := affineWeights hp rightVertex rightVertex_injective
  let term (i j : Fin 4) :=
    (a i * b j) * motionEquation p v (leftVertex i) (rightVertex j)
  have sumZero : (∑ i, ∑ j, term i j) = 0 := by
    dsimp only [term, motionEquation]
    simp only [mul_add, Finset.sum_add_distrib]
    have coordinate (k : Fin 2) :=
      stressIdentity a (fun i => p (leftVertex i) k) (fun i => v (leftVertex i) k)
        b (fun j => p (rightVertex j) k) (fun j => v (rightVertex j) k)
        ha (hpa k) hb (hpb k)
    rw [coordinate 0, coordinate 1, add_zero]
  have vanished (i j : Fin 4) (hij : i ≠ 0 ∨ j ≠ 0) : term i j = 0 := by
    have adj : planarExample.Adj (leftVertex i) (rightVertex j) := by
      left
      refine Or.inl ⟨by exact i.isLt, ?_, ?_, ?_⟩
      · change 4 ≤ 4 + j.val
        omega
      · change 4 + j.val < 8
        omega
      · rintro ⟨hi, hj⟩
        exact hij.elim (fun hn => hn (leftVertex_injective hi))
          (fun hn => hn (rightVertex_injective hj))
    simp [term, h _ _ adj]
  rw [Finset.sum_eq_single (0 : Fin 4), Finset.sum_eq_single (0 : Fin 4)] at sumZero
  · simpa [term, ha0, hb0, leftVertex, rightVertex] using sumZero
  · exact fun j _ hj => vanished 0 j (Or.inr hj)
  · simp
  · intro i _ hi
    exact Finset.sum_eq_zero (fun j _ => vanished i j (Or.inl hi))
  · simp

-- After fixing vertices 1 and 4, propagate zero velocity along pairs of edges.
private theorem motion_eq_zero {p v : Fin 9 → Fin 2 → ℝ} (hp : inGeneralPosition p)
    (h : ∀ i j, planarExample.Adj i j → motionEquation p v i j = 0)
    (h1 : v 1 = 0) (h4 : v 4 = 0) : v = 0 := by
  have hv8 := vanish_of_two_edges (noncollinear hp (by decide : (8 : Fin 9) ≠ 1)
    (by decide : (8 : Fin 9) ≠ 4) (by decide)) h1 h4 (h 8 1 (by decide)) (h 8 4 (by decide))
  have hv0 := vanish_of_two_edges (noncollinear hp (by decide : (0 : Fin 9) ≠ 4)
    (by decide : (0 : Fin 9) ≠ 8) (by decide)) h4 hv8 (complete_missing_edge hp h) (h 0 8 (by decide))
  have right (i : Fin 9) (hi : 5 ≤ i.val) (hi' : i.val < 8) : v i = 0 := by
    have e0 : planarExample.Adj i 0 := Or.inr (Or.inl ⟨by decide, by omega, hi', by omega⟩)
    have e1 : planarExample.Adj i 1 := Or.inr (Or.inl ⟨by decide, by omega, hi', by omega⟩)
    exact vanish_of_two_edges (noncollinear hp (by omega) (by omega) (by decide)) hv0 h1
      (h i 0 e0) (h i 1 e1)
  have left (i : Fin 9) (hi : 2 ≤ i.val) (hi' : i.val < 4) : v i = 0 := by
    have e4 : planarExample.Adj i 4 := Or.inl (Or.inl ⟨hi', by decide, by decide, by omega⟩)
    have e5 : planarExample.Adj i 5 := Or.inl (Or.inl ⟨hi', by decide, by decide, by omega⟩)
    exact vanish_of_two_edges (noncollinear hp (by omega) (by omega) (by decide)) h4
      (right 5 (by decide) (by decide)) (h i 4 e4) (h i 5 e5)
  funext i
  fin_cases i
  · exact hv0
  · exact h1
  · exact left 2 (by decide) (by decide)
  · exact left 3 (by decide) (by decide)
  · exact h4
  · exact right 5 (by decide) (by decide)
  · exact right 6 (by decide) (by decide)
  · exact right 7 (by decide) (by decide)
  · exact hv8

private theorem displacement_ne_zero {p : Fin 9 → Fin 2 → ℝ} (hp : inGeneralPosition p) :
    p 4 0 - p 1 0 ≠ 0 ∨ p 4 1 - p 1 1 ≠ 0 := by
  by_contra! h
  apply noncollinear hp (by decide : (1 : Fin 9) ≠ 4) (by decide : (1 : Fin 9) ≠ 8) (by decide)
  change (p 4 0 - p 1 0) * (p 8 1 - p 1 1) -
    (p 4 1 - p 1 1) * (p 8 0 - p 1 0) = 0
  rw [h.1, h.2]
  ring

-- Two translations and a rotation about vertex 1 parametrize the kernel.
private def standardMotion (p : Fin 9 → Fin 2 → ℝ) (s : Fin 3 → ℝ) (i : Fin 9) : Fin 2 → ℝ :=
  ![s 0 - s 2 * (p i 1 - p 1 1), s 1 + s 2 * (p i 0 - p 1 0)]

private theorem standardMotion_equation (p : Fin 9 → Fin 2 → ℝ) (s : Fin 3 → ℝ) (i j : Fin 9) :
    motionEquation p (standardMotion p s) i j = 0 := by
  simp [motionEquation, standardMotion]
  ring

private theorem motionEquation_sub (p v w : Fin 9 → Fin 2 → ℝ) (i j : Fin 9) :
    motionEquation p (v - w) i j = motionEquation p v i j - motionEquation p w i j := by
  simp [motionEquation]
  ring

private theorem standardMotion_classifies {p v : Fin 9 → Fin 2 → ℝ} (hp : inGeneralPosition p)
    (h : ∀ i j, planarExample.Adj i j → motionEquation p v i j = 0) :
    ∃ s, v = standardMotion p s := by
  let dx := p 4 0 - p 1 0
  let dy := p 4 1 - p 1 1
  let x := v 4 0 - v 1 0
  let y := v 4 1 - v 1 1
  have hlinear : dx * x + dy * y = 0 := h 4 1 (by decide)
  obtain ⟨t, htX, htY⟩ : ∃ t : ℝ, x = -(t * dy) ∧ y = t * dx := by
    by_cases hx : dx = 0
    · have hy : dy ≠ 0 := (displacement_ne_zero hp).resolve_left (not_not_intro hx)
      have hy0 : y = 0 := by
        apply (mul_eq_zero.mp (show dy * y = 0 by simpa [hx] using hlinear)).resolve_left hy
      refine ⟨-x / dy, ?_, by simp [hx, hy0]⟩
      rw [div_mul_cancel₀ _ hy, neg_neg]
    · refine ⟨y / dx, ?_, (div_mul_cancel₀ _ hx).symm⟩
      apply (mul_left_cancel₀ hx)
      calc
        dx * x = -(dy * y) := by linarith only [hlinear]
        _ = dx * -(y / dx * dy) := by
          rw [mul_neg, ← mul_assoc, mul_comm dx, div_mul_cancel₀ _ hx, mul_comm dy]
  let s : Fin 3 → ℝ := ![v 1 0, v 1 1, t]
  let w := standardMotion p s
  have hd : ∀ i j, planarExample.Adj i j → motionEquation p (v - w) i j = 0 := by
    intro i j hij
    rw [motionEquation_sub, h i j hij, standardMotion_equation, sub_self]
  have h1 : (v - w) 1 = 0 := by
    ext k
    fin_cases k <;> simp [w, s, standardMotion]
  have h4 : (v - w) 4 = 0 := by
    ext k
    fin_cases k
    · change v 4 0 - (v 1 0 - t * dy) = 0
      change v 4 0 - v 1 0 = -(t * dy) at htX
      linarith only [htX]
    · change v 4 1 - (v 1 1 + t * dx) = 0
      change v 4 1 - v 1 1 = t * dx at htY
      linarith only [htY]
  exact ⟨s, sub_eq_zero.mp (motion_eq_zero hp hd h1 h4)⟩

private theorem standardMotion_injective {p : Fin 9 → Fin 2 → ℝ} (hp : inGeneralPosition p) :
    Function.Injective (standardMotion p) := by
  intro s t h
  have h0 := congrFun (congrFun h 1) 0
  have h1 := congrFun (congrFun h 1) 1
  simp [standardMotion] at h0 h1
  have hX := congrFun (congrFun h 4) 0
  have hY := congrFun (congrFun h 4) 1
  simp only [standardMotion, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1] at hX hY
  have h2 : s 2 = t 2 := by
    apply sub_eq_zero.mp
    rcases displacement_ne_zero hp with hdx | hdy
    · apply (mul_eq_zero.mp (show (s 2 - t 2) * (p 4 0 - p 1 0) = 0 by
        linear_combination hY)).resolve_right hdx
    · apply (mul_eq_zero.mp (show (s 2 - t 2) * (p 4 1 - p 1 1) = 0 by
        linear_combination -hX)).resolve_right hdy
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private theorem rigidityMatrix_apply (p : Fin 9 → Fin 2 → ℝ) (v : Fin 9 × Fin 2 → ℝ)
    (edge : {e : Fin 9 × Fin 9 // e.1 < e.2 ∧ planarExample.Adj e.1 e.2}) :
    (rigidityMatrix planarExample p).mulVecLin v edge =
      motionEquation p (fun i k => v (i, k)) edge.val.1 edge.val.2 := by
  let i := edge.val.1
  let j := edge.val.2
  have hij : i ≠ j := edge.prop.1.ne
  rw [Matrix.mulVecLin_apply]
  change (∑ ij : Fin 9 × Fin 2, (rigidityMatrix planarExample p) edge ij * v ij) = _
  rw [Fintype.sum_prod_type_right]
  have eq (k : Fin 2) :
      (∑ a : Fin 9, (rigidityMatrix planarExample p) edge (a, k) * v (a, k)) =
        (p i k - p j k) * (v (i, k) - v (j, k)) := by
    change (∑ a : Fin 9, (if a = i then p i k - p j k
      else if a = j then p j k - p i k else 0) * v (a, k)) = _
    have h (a : Fin 9) :
        (if a = i then p i k - p j k else if a = j then p j k - p i k else 0) * v (a, k) =
          (if a = i then (p i k - p j k) * v (a, k) else 0) +
          (if a = j then (p j k - p i k) * v (a, k) else 0) := by
      by_cases hi : a = i
      · subst a
        simp [hij]
      · by_cases hj : a = j <;> simp [hi, hj, hij.symm]
    simp_rw [h, Finset.sum_add_distrib]
    simp
    ring
  simp only [eq, Fin.sum_univ_two]
  rfl

private theorem matrixKernel_iff (p : Fin 9 → Fin 2 → ℝ) (v : Fin 9 × Fin 2 → ℝ) :
    v ∈ LinearMap.ker (rigidityMatrix planarExample p).mulVecLin ↔
      ∀ i j, planarExample.Adj i j → motionEquation p (fun a k => v (a, k)) i j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv i j adj
    rcases lt_or_gt_of_ne (planarExample.ne_of_adj adj) with hlt | hgt
    · let edge : {e : Fin 9 × Fin 9 // e.1 < e.2 ∧ planarExample.Adj e.1 e.2} :=
        ⟨(i, j), hlt, adj⟩
      have hzero := congrFun hv edge
      rw [rigidityMatrix_apply] at hzero
      exact hzero
    · rw [motionEquation_symm]
      let edge : {e : Fin 9 × Fin 9 // e.1 < e.2 ∧ planarExample.Adj e.1 e.2} :=
        ⟨(j, i), hgt, adj.symm⟩
      have hzero := congrFun hv edge
      rw [rigidityMatrix_apply] at hzero
      exact hzero
  · intro hv
    funext edge
    rw [rigidityMatrix_apply]
    exact hv _ _ edge.prop.2

private def motionParametrization (p : Fin 9 → Fin 2 → ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] LinearMap.ker (rigidityMatrix planarExample p).mulVecLin where
  toFun s := ⟨fun z => standardMotion p s z.1 z.2,
    (matrixKernel_iff p _).mpr (fun i j _ => standardMotion_equation p s i j)⟩
  map_add' s t := by
    apply Subtype.ext
    funext z
    obtain ⟨i, k⟩ := z
    fin_cases k <;> simp [standardMotion] <;> ring
  map_smul' r s := by
    apply Subtype.ext
    funext z
    obtain ⟨i, k⟩ := z
    fin_cases k <;> simp [standardMotion] <;> ring

theorem planarExample_rank_rigid (p : Fin 9 → Fin 2 → ℝ) (hp : inGeneralPosition p) :
    rankRigid planarExample p := by
  let equiv := LinearEquiv.ofBijective (motionParametrization p) ⟨?_, ?_⟩
  · have hker := equiv.finrank_eq
    have hdim := (rigidityMatrix planarExample p).mulVecLin.finrank_range_add_finrank_ker
    simp at hker hdim
    unfold rankRigid Matrix.rank
    change Module.finrank ℝ (LinearMap.range (rigidityMatrix planarExample p).mulVecLin) = 15
    omega
  · intro s t h
    have he (i : Fin 9) (k : Fin 2) := congrFun (congrArg Subtype.val h) (i, k)
    exact standardMotion_injective hp (funext fun i => funext (he i))
  · intro v
    obtain ⟨s, hs⟩ := standardMotion_classifies hp ((matrixKernel_iff p v.val).mp v.prop)
    refine ⟨s, Subtype.ext (funext fun z => ?_)⟩
    exact (congrFun (congrFun hs z.1) z.2).symm

theorem wishpool_solution : wishpool_target_prop :=
  ⟨planarExample_unique_triangle, planarExample_no_completion, planarExample_not_saturated,
    planarExample_rank_rigid⟩
