import Pole261

/-! A homogeneous chart with a positive first coordinate throughout
the recurrent support and with all nonsaddle equilibria separated by
affine lines. -/
open Set Filter
noncomputable section
namespace Chambers.Network
open Chambers.Affine
variable {f g : Coeff} {N : Network f}

structure Screen (N : Network f) (g : Coeff) (G : Space → Plane) : Prop where
  sky : N.Sky g G
  base : vel g 0 = 0
  pos : ∀ p ∈ N.support, 0 < (G p).1
  cuts : ∀ p, vel g p = 0 → 0 ≤ det g p → ∃ v,
    N.Sided (fun q => wedge v (G q-q.2 • p))
  axial : ∀ v : Plane, v ≠ 0 → (∀ t : ℝ, wedge v (vel g (t • v)) = 0) →
    N.Sided (fun q => wedge v (G q))

theorem push_line (M : Matrix2) (u p v : Plane) (q : Space) :
    wedge (act M v) (high M u q-q.2 • (act M p+u)) = determinant M * line p v q := by
  rw [high,smul_add,add_sub_add_right_eq_sub,←act_scale,←act_sub,act_wedge]
  rfl

theorem push_sided {M : Matrix2} {u p v : Plane}
    (hm : determinant M ≠ 0) (h : N.Sided (line p v)) :
    N.Sided (fun q => wedge (act M v) (high M u q-q.2 • (act M p+u))) := by
  simpa only [push_line] using h.const_mul hm

theorem screen_of_sided (N : Network f) {p : Plane} (hp : vel f p = 0)
    (hd : 0 < det f p) (he : Axes.Eligible f p)
    (hc : ∀ q, vel f q = 0 → 0 ≤ det f q → ∃ v, N.Sided (line q v)) :
    ∃ g G, N.Screen g G := by
  obtain ⟨v,hv⟩ := hc p hp hd.le
  obtain ⟨s,_,hv⟩ := hv.scale
  let w := s • v
  have hw (q : Space) (hq : q ∈ N.support) : 0 < line p w q := by
    have hi : line p w q = s*line p v q := by simp [line,w,wedge]; ring
    rw [hi]; exact hv q hq
  have hn : w ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := N.inhabit
    have hh := hw _ (N.knot_mem ha)
    simp [he,line,wedge] at hh
  let M : Matrix2 := ((-w.2,w.1),(w.1,w.2))
  have hm : determinant M ≠ 0 := by
    have hh : determinant M = -Affine.sq w := by simp [M,determinant,wedge,Affine.sq]; ring
    rw [hh]; exact neg_ne_zero.mpr (sq_pos hn).ne'
  let u := -act M p
  have hu : act M p+u = 0 := add_neg_cancel _
  let g := change M u f
  have h : Pushes M u f g := change_spec _ _ _ hm
  have hb : vel g 0 = 0 := by simpa [hu,hp,act_zero] using h.forward p
  refine ⟨g,high M u,N.sky h,hb,?_,?_,?_⟩
  · intro q hq
    have hx : (high M u q).1 = line p w q := by simp [M,act,line,high,u,wedge]; ring
    rw [hx]; exact hw _ hq
  · intro q hq hd'
    let a := act (inv M) (q-u)
    have ha : act M a + u = q := by simp [a,act_inv _ _ hm]
    rw [←ha,h.forward] at hq
    rw [←ha,(h.eigenvalues _).2] at hd'
    obtain ⟨v,hv⟩ := hc _ (not_ne_iff.mp fun hz => h.act_ne hz hq) hd'
    exact ⟨act M v,ha ▸ push_sided hm hv⟩
  intro v hv ht
  let r := act (inv M) v
  have h₁ : act M r = v := act_inv _ _ hm
  have h₂ : r ≠ 0 := h.inverse.act_ne hv
  have h₃ (t : ℝ) : wedge r (vel f (p+t • r)) = 0 := by
    apply (mul_eq_zero.mp (show determinant M * wedge r (vel f (p+t • r)) = 0 from ?_)).resolve_left hm
    rw [←act_wedge,←h.forward,act_add,act_scale,add_right_comm,hu,zero_add,h₁,ht]
  have hw := N.invariant_cut hp hd h₂ h₃ (he _ h₂ h₃)
  simpa only [hu,h₁,smul_zero,sub_zero] using push_sided (u:=u) hm hw

theorem screen (N : Network f) (hc : Collar.Clear f) (hi : LeadingRegular f)
    (hl : leadingTag f = 2) : ∃ g G, N.Screen g G := by
  obtain ⟨p,hp,hd,he⟩ := Axes.choose hi hc.simple hl
  have hs := Axes.sparse hi hc.simple hl
  exact N.screen_of_sided hp hd he (fun _ => Axes.cut N hs hc)

end Chambers.Network