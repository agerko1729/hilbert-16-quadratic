import BinestLine261

/-! A cycle in the upper half-plane lies strictly above
the saddle ordinate and on the positive side of the saddle
secant. Both statements follow at a minimum of a linear
functional. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Data
theorem Circle.least {f : Coeff} {p : Plane} {K : Set Plane} (h : Circle f p K)
    (c d : ℝ) : ∃ u ∈ K, (∀ v ∈ K, c*u.1+d*u.2 ≤ c*v.1+d*v.2) ∧
      c*(vel f u).1+d*(vel f u).2=0 := by
  have he := FourCycles.Rotation.compact_orbit h.orbit
  obtain ⟨z,hz,_,_,rfl⟩ := h.orbit
  let F := fun p : Plane => c*p.1+d*p.2
  have hc : Continuous F := by unfold F;fun_prop
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := he.exists_isMinOn (range_nonempty z) hc.continuousOn
  have hm : IsLocalMin (F ∘ z) t := Eventually.of_forall (fun u => ht (mem_range_self u))
  refine ⟨z t,mem_range_self t,fun _ hv => ht hv,hm.hasDerivAt_eq_zero ?_⟩
  have hu := hz t
  rw [field_eval] at hu
  exact ((show HasDerivAt (fun t => (z t).1) (vel f (z t)).1 t from hu.fst).const_mul c).add
    ((show HasDerivAt (fun t => (z t).2) (vel f (z t)).2 t from hu.snd).const_mul d)

theorem in_disk {K : Set Plane} {p q : Plane} (h : q ∈ K) : q ∈ Disk p K := ⟨q,h,1,⟨zero_le_one,le_rfl⟩,by simp⟩
namespace Data
variable {w : Data} {K : Set Plane} (h : w.Roots) (hq : w.q < 0) (hc : Circle w.wall w.a K)
include h hq

theorem Roots.above : 1 < w.X*w.a.2 := by
  have he : w.A*w.a.2=1 := by unfold a Chart.pt;dsimp only;field_simp [h.A.ne']
  rw [←he]
  exact mul_lt_mul_of_pos_right (h.far hq).1 (w.sides h).1

include hc
theorem height {p : Plane} (hp : p ∈ K) : 1 < w.X*p.2 := by
  obtain ⟨u,hu,hmin,he⟩ := hc.least 0 1
  simp only [zero_mul,zero_add,one_mul] at hmin he
  suffices hs : 1 < w.X*u.2 from hs.trans_le (mul_le_mul_of_nonneg_left (hmin p hp) h.X.le)
  by_contra! hs
  have hy := hc.positive (w.rectangular _) one_ne_zero (w.sides h).1 (in_disk hu)
  have ha := (mul_lt_mul_of_pos_right (h.far hq).1 hy).trans_le hs
  have hn : normal u=0 := (w.wall_y u).symm.trans he
  have h₁ : w.H u ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hy
    linarith only [hn,w.normal_eq u,mul_nonneg (sub_nonneg.mpr hs) (add_pos zero_lt_one (mul_pos h.Y hy)).le]
  have h₂ : w.L u < 0 := by
    apply neg_of_mul_neg_right _ hy.le
    linarith only [hn,w.normal_left u,mul_pos (sub_pos.mpr ha) (add_pos zero_lt_one (mul_pos h.B hy))]
  have h₃ : (vel w.wall u).1 ≤ 0 := by
    rw [split_x,hn,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos_of_neg_of_neg hq h₂).le h₁
  have h₄ : u.2 < w.a.2 := lt_of_mul_lt_mul_left (hs.trans_lt (h.above hq)) h.X.le
  have ht := hc.turn hu
  have hh : (jac w.wall w.a).1.2=w.a.2 := by simp [jac,wall,form,Chart.rect]
  rw [hh,wedge,he,mul_zero,zero_sub,Prod.snd_sub] at ht
  exact (mul_nonpos_of_nonneg_of_nonpos (w.sides h).1.le
    (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₄.le) h₃))).not_gt ht

theorem guarded {p : Plane} (hp : p ∈ K) : 0 < w.H p := by
  obtain ⟨u,hu,hmin,he⟩ := hc.least 1 w.V
  have hp' := hmin p hp
  suffices hs : 0 < w.H u by unfold H at hs ⊢;linarith only [hp',hs]
  by_contra! hs
  have ha := height h hq hc hu
  have hy := pos_of_mul_pos_right (zero_lt_one.trans ha) h.X.le
  have hb := (h.separated hq ha).trans_le hs
  have hn : normal u < 0 := by
    rw [w.normal_eq]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hy.le hs)
      (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (add_pos zero_lt_one (mul_pos h.Y hy)))
  have hd : 0 < w.k+w.V := add_pos h.k (mul_pos h.X h.Y)
  rw [split_x,wall_y] at he
  linarith only [he,mul_neg_of_pos_of_neg hd hn,mul_nonpos_of_nonneg_of_nonpos (mul_pos_of_neg_of_neg hq hb).le hs]

theorem guarded_disk {p : Plane} (hp : p ∈ Disk w.a K) : 0 < w.H p := by
  obtain ⟨u,hu,t,ht,rfl⟩ := hp
  have ha : 0 < w.H w.a := by rw [←w.l_mark h.A.ne'];exact h.separated hq (h.above hq)
  have hb := guarded h hq hc hu
  rcases ht.1.eq_or_lt with rfl|ht'
  · simpa
  have he := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos ht' hb)
  simp only [H,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub] at he ⊢
  linarith only [he]

end Data
end Chambers.Binest
