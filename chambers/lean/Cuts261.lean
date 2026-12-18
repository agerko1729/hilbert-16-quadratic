import Frames261

/-! The cutting condition is intrinsic to the affine chart. It asks that
for each nonsaddle zero there is a line through it missed by the network. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine
variable {f : Coeff} {N : Network f}

theorem Sided.const_mul {L : Space → ℝ} (h : N.Sided L) {k : ℝ} (hk : k ≠ 0) :
    N.Sided (fun p => k * L p) := by
  rcases lt_or_gt_of_ne hk with hk|hk <;> rcases h with h|h
  · exact .inr fun p hp => mul_neg_of_neg_of_pos hk (h p hp)
  · exact .inl fun p hp => mul_pos_of_neg_of_neg hk (h p hp)
  · exact .inl fun p hp => mul_pos hk (h p hp)
  · exact .inr fun p hp => mul_neg_of_pos_of_neg hk (h p hp)

def Cuts (N : Network f) (g : Coeff) (G : Space → Plane) : Prop :=
  ∀ p, vel g p = 0 → 0 ≤ det g p → ∃ v, N.Sided (fun q => wedge v (G q - p))

variable {g : Coeff} {G : Space → Plane}

theorem Cuts.push (C : N.Cuts g G) {M : Matrix2} {u : Plane} {k : Coeff}
    (h : Pushes M u g k) : N.Cuts k (fun q => act M (G q)+u) := by
  intro p hp hd
  let r := act (inv M) (p-u)
  have he : act M r + u = p := by simp [r,act_inv _ _ h.nonsingular]
  rw [←he,h.forward] at hp
  rw [←he,(h.eigenvalues _).2] at hd
  obtain ⟨v,hv⟩ := C r (not_ne_iff.mp fun hz => h.act_ne hz hp) hd
  refine ⟨act M v,?_⟩
  rw [←he]
  simpa only [add_sub_add_right_eq_sub,←act_sub,act_wedge] using hv.const_mul h.nonsingular

theorem cuts_align (C : N.Chart g G) (hc : N.Cuts g G)
    {p : Plane} (hp : vel g p = 0) (hd : 0 < det g p) :
    ∃ k H, N.Chart k H ∧ N.Cuts k H ∧ vel k 0 = 0 ∧ 0 < det k 0 ∧
      N.Sided (fun q => (H q).1) := by
  obtain ⟨v,hv⟩ := hc p hp hd.le
  have hn : v ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := N.inhabit
    exact hv.ne (N.knot_mem ha) (by simp [he,wedge])
  let M : Matrix2 := ((-v.2,v.1),(v.1,v.2))
  have hm : determinant M = -Affine.sq v := by simp [M,determinant,wedge,Affine.sq]; ring
  have ht := change_spec M (-act M p) g (by rw [hm]; exact neg_ne_zero.mpr (sq_pos hn).ne')
  refine ⟨_,_,C.push ht,hc.push ht,?_,?_,?_⟩
  · simpa [hp,act_zero] using ht.forward p
  · have hh := (ht.eigenvalues p).2
    rw [add_neg_cancel] at hh
    rw [hh]; exact hd
  convert hv using 1
  funext q
  simp [M,act,wedge]; ring

theorem Chart.invariant_line (C : N.Chart g G) {p v : Plane}
    (hp : vel g p = 0) (hd : 0 < det g p) (hv : v ≠ 0)
    (he : ∀ t : ℝ, wedge v (vel g (p+t • v)) = 0) :
    N.Sided (fun q => wedge v (G q-p)) := by
  let M : Matrix2 := ((v.1,-v.2),(v.2,v.1))
  have hm : determinant M = Affine.sq v := by simp [M,determinant,wedge,Affine.sq]; ring
  have hh := (sq_pos hv).ne'
  let k := change M (-act M p) g
  have ht : Pushes M (-act M p) g k := change_spec _ _ _ (hm.trans_ne hh)
  have ha : vel k 0 = 0 := by simpa [hp,act_zero] using ht.forward p
  have hb : 0 < det k 0 := by
    have he := (ht.eigenvalues p).2
    rw [add_neg_cancel] at he
    rw [he]; exact hd
  have hy (q : Plane) : (act M q).2 = wedge v q := by simp [act,M,wedge]; ring
  have hk (s : ℝ) : (vel k (s,0)).2 = 0 := by
    let t := s / Affine.sq v
    have hw : act M v = (Affine.sq v,0) := by ext <;> simp [act,M,Affine.sq] <;> ring
    have hi : act M (p+t • v)+(-act M p) = (s,0) := by
      rw [act_add,act_scale,hw]
      ext <;> simp [t,hh]
    rw [←hi,ht.forward,hy,he]
  have he₁ := hk 1
  have he₂ := hk (-1)
  simp [vel,hom,(Chart.constants ha).2] at he₁ he₂
  have ho := (C.push ht).horizontal ha hb (by linarith only [he₁,he₂]) (by linarith only [he₁,he₂])
  simpa only [←sub_eq_add_neg,←act_sub,hy] using ho

theorem Chart.strict_line (C : N.Chart g G) (p v : Plane)
    (hv : ∀ q ∈ N.support, wedge v (G q-p) = 0 → 0 < wedge v (vel g (G q))) :
    N.Sided (fun q => wedge v (G q-p)) := by
  let L := fun q => wedge v (G q-p)
  have hc (q : Space) (hq : q ∈ N.knots) : ContinuousAt L q := by
    have he := C.cont _ (N.knot_mem hq)
    unfold L wedge
    fun_prop
  have hd {a b z} (e : N.Track a b z) (t : ℝ) :
      HasDerivAt (L ∘ z) ((z t).2*wedge v (vel g (G (z t)))) t := by
    exact ((((C.Y e t).sub_const p.2).const_mul v.1).sub
      (((C.X e t).sub_const p.1).const_mul v.2)).congr_deriv (by unfold wedge; ring)
  apply N.sided_of_up hc _ (fun _ _ _ e t => (hd e t).differentiableAt)
  · intro i j z e t hz
    rw [(hd e t).deriv]
    exact mul_pos (C.pos _ (N.track_mem e t)) (hv _ (N.track_mem e t) hz)
  intro q hq he
  have hh := hv q (N.knot_mem hq) he
  simp [(C.knot _ hq).1,wedge] at hh

end Chambers.Network