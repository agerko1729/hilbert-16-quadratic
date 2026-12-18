import PivotBoth261

/-! Every finite circuit has a unique uncut focus, provided two
distinct weak foci are absent. This allows one weak focus. -/
open Set Filter
noncomputable section
namespace Chambers.Network
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {p q : Plane}

def WeakUnique (f : Coeff) : Prop :=
  {p | vel f p = 0 ∧ 0 < det f p ∧ tr f p = 0}.Subsingleton

theorem double_interior (H : N.Interior) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (hp : vel f p = 0) (hq : vel f q = 0) (h₁ : 0 < det f p) (h₂ : 0 < det f q)
    (hc : N.Uncut p) (hd : N.Uncut q) (hn : q ≠ p) : tr f p = 0 ∧ tr f q = 0 := by
  obtain ⟨v,hv,ha⟩ := has_root f
  have hfp := N.uncut_focus hi hs hp h₁ hc
  have hfq := N.uncut_focus hi hs hq h₂ hd
  obtain ⟨a,ha',hv'⟩ := separator hv ha (contrast hp hq hn hv hfp hfq)
  have haway : N.Away v := fun q hq hw => ((H _ hq).ne' hw).elim
  obtain ⟨hw,r,hr,s,hs',hrs,hvr,hvs⟩ := force_endpoints hv ha ha' haway (no_side hc hd hv')
  have hl := ((infinity_regular_iff _).mp hi).1
  have hfin : (Zeros.saddles f).Finite := (Zeros.finite hl hs).subset (fun _ h => h.1)
  have hpair : {r,s} = Zeros.saddles f := eq_of_subset_of_ncard_le
    (insert_subset hr (singleton_subset_iff.mpr hs'))
    (by rw [ncard_pair hrs]; exact saddle_bound hl hs hp hq hn h₁ h₂) hfin
  let w := q-p
  let M : Matrix2 := ((-w.2,-v.2),(w.1,v.1))
  let u := (-wedge w p,-wedge v a)
  let G := fun b => act M b + u
  have hm : determinant M ≠ 0 := by
    intro he
    have he' : wedge v (p-a) = wedge v (q-a) := by
      simp only [determinant,wedge,M,w,Prod.fst_sub,Prod.snd_sub] at *
      linear_combination he
    rw [he'] at hv'
    exact (mul_self_nonneg _).not_gt hv'
  let g := change M u f
  have ht : Pushes M u f g := change_spec _ _ _ hm
  have hX (b : Plane) : (G b).1 = wedge w (b-p) := by simp [G,M,u,wedge,act]; ring
  have hY (b : Plane) : (G b).2 = wedge v (b-a) := by simp [G,M,u,wedge,act]; ring
  have hy' (b : Plane) : (act M b).2 = wedge v b := by simp [act,M,wedge]; ring
  have hall (x : ℝ) : (vel g (x,0)).2 = 0 := by
    let b := act (inv M) ((x,0)-u)
    have hb : G b = (x,0) := by simp [G,b,act_inv _ _ hm]
    have he : wedge v (b-a) = 0 := by rw [←hY,hb]
    obtain ⟨t,he⟩ := Equator.proportional hv he
    have he' : b = a+t • v := by rw [←he]; abel
    rw [←hb,show G b = act M b+u from rfl,ht.forward,hy',he',constant ha ha',hw]
  have hzero (b : Plane) (h : vel f b = 0) : vel g (G b) = 0 := by
    rw [show G b = act M b+u from rfl,ht.forward,h,act_zero]
  have hP : G p = (0,(G p).2) := Prod.ext (by simp [hX,wedge]) rfl
  have hQ : G q = (0,(G q).2) := Prod.ext (by simp [hX,w,wedge]; ring) rfl
  have hR : G r = ((G r).1,0) := Prod.ext rfl ((hY r).trans hvr)
  have hS : G s = ((G s).1,0) := Prod.ext rfl ((hY s).trans hvs)
  have hh : (G r).1 ≠ (G s).1 := by
    intro he
    have hj : G r = G s := Prod.ext he (by rw [hY,hY,hvr,hvs])
    have hk := congrArg (act (inv M)) (add_right_cancel hj)
    rw [inv_act _ _ hm,inv_act _ _ hm] at hk
    exact hrs hk
  have hv'' : (G p).2*(G q).2 < 0 := by rw [hY,hY]; exact hv'
  have hp' : vel g (0,(G p).2) = 0 := by rw [←hP,hzero _ hp]
  have hq' : vel g (0,(G q).2) = 0 := by rw [←hQ,hzero _ hq]
  have hdet (b : Plane) (hb : b ∈ Zeros.saddles f) : det g (G b) < 0 := by
    change det g (act M b+u) < 0
    rw [(ht.eigenvalues b).2]; exact hb.2
  have hform := Dissipation.form hall hv'' hp' hq' (hR ▸ hzero r hr.1) (hS ▸ hzero s hs'.1)
    hh (hR ▸ hdet r hr) (hS ▸ hdet s hs')
  have C : N.Chart g (G ∘ affine) := (N.chart H).push ht
  have hk (b : Space) (hb : b ∈ N.knots) : (G (affine b)).2 = 0 := by
    have hv : affine b ∈ Zeros.saddles f := (N.chart H).knot b hb
    rw [←hpair] at hv
    rcases hv with hv|hv
    · rw [hv,hY,hvr]
    rw [mem_singleton_iff.mp hv,hY,hvs]
  have hit {b : Plane} (hu : N.Uncut b) : ∃ c ∈ N.support, (G (affine c)).2 = (G b).2 := by
    obtain ⟨c,hc,he⟩ := (N.uncut_iff b).mp hu v
    rw [finite_line b v (H _ hc).ne'] at he
    have ht := (mul_eq_zero.mp he).resolve_left (H _ hc).ne'
    refine ⟨c,hc,?_⟩
    rw [hY,hY]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at ht ⊢
    linear_combination ht
  obtain ⟨c,hc,hc'⟩ := hit hc
  obtain ⟨d,hd,hd'⟩ := hit hd
  obtain ⟨hg₁,hg₄⟩ := Dissipation.neutralized C hform hk hc hd
    (by simpa [hc',hd'] using hv'')
  obtain ⟨_,_,hg₈,_,hg₁₁⟩ := Dissipation.laws hall hv'' hp' hq'
  have he (b : Plane) (hb : (G b).1 = 0) : tr f b = 0 := by
    rw [←(ht.eigenvalues _).1]
    change tr g (G b) = 0
    simp [tr,hg₁,hg₄,hg₈,hg₁₁,hb]
  exact ⟨he p (congrArg Prod.fst hP),he q (congrArg Prod.fst hQ)⟩

theorem pivot_finite (N : Network f) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (hw : WeakUnique f) (hN : N.Interior) : ∃ p, N.Pivot p := by
  apply N.pivot_of_unique hi hs
  intro p q hp hq hd he ha hb
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := double_interior hN hi hs hp hq hd he ha hb hn
  exact hn (hw ⟨hq,he,h₂⟩ ⟨hp,hd,h₁⟩)

theorem pivot_interior (N : Network f) (hi : ¬badInfinity f) (hf : ¬badFinite f)
    (hN : N.Interior) : ∃ p, N.Pivot p := by
  apply N.pivot_finite hi (fun p hp hd => hf ⟨p,hp,.inl hd⟩) _ hN
  rintro p ⟨hp,hd,ht⟩
  exact (hf ⟨p,hp,.inr ⟨hd,ht⟩⟩).elim

end Chambers.Network