import SecHigh261

/-! If r<0, the gap forces v+1-u>0. Holding v fixed
and shrinking x,r by a common positive factor preserves
all strict tests. The interval from the new r to 0 works
by concavity of both the gap and first sign in r. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
variable {x u r v w t : ℝ} {f : Coeff}

def margin (x u r v : ℝ) := 4*A x u r v*v-(H x u r)^2

theorem Good.margin (h : Good x u r v) : 0<SecWeak.margin x u r v := sub_pos.mpr h.gap.2

theorem Good.floor (h : Good x u r v) (hr : r<0) : 0<v+1-u := by
  have hx : 0<x := by linarith only [hr,h.trace]
  have hm := mul_neg_of_pos_of_neg hx hr
  by_contra! hn
  have hg := h.gap.2
  unfold A H at hg
  linarith only [hg,sq_nonneg (x-r*(1-u)),mul_nonpos_of_nonpos_of_nonneg hn h.gap.bpos.le,
    mul_nonneg_of_nonpos_of_nonpos hm.le hn]

theorem affine_pos {p q t : ℝ} (hp : 0<p) (hq : 0<q) (ht : t ∈ Icc (0:ℝ) 1) :
    0<(1-t)*p+t*q := by
  rcases ht.1.eq_or_lt with rfl|h
  · simpa using hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos h hq)

theorem Good.shrink (h : Good x u r v) (hr : r<0) (ht : t ∈ Ioc (0:ℝ) 1) :
    Good (t*x) u (t*r) v := by
  have hx : 0<x := by linarith only [hr,h.trace]
  have hs : t^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith only [ht.1,ht.2]⟩
  have he : 0<4*(v+1-u)*v := mul_pos (mul_pos (by norm_num) (h.floor hr)) h.gap.bpos
  refine ⟨?_,by rw [←mul_add];exact mul_pos ht.1 h.trace,⟨?_,?_⟩,?_⟩
  · rw [mul_pow];exact (mul_le_of_le_one_left (sq_nonneg _) hs.2).trans_lt h.ang
  · unfold A;exact sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos ht.1 hx) (mul_neg_of_pos_of_neg ht.1 hr)).trans (h.floor hr))
  · apply sub_pos.mp
    change 0<SecWeak.margin (t*x) u (t*r) v
    rw [show SecWeak.margin (t*x) u (t*r) v=(1-t^2)*(4*(v+1-u)*v)+t^2*SecWeak.margin x u r v by
      unfold SecWeak.margin A H;ring]
    exact affine_pos he h.margin hs
  rw [show E (t*x) u (t*r) v=t*(E x u r v+(1-t^2)*x*r^2*u) by unfold E;ring]
  exact mul_pos ht.1 (add_pos_of_pos_of_nonneg h.vol
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hx.le) (sq_nonneg _)) h.pos.le))

theorem Good.flat (h : Good x u r v) (hr : r<0) (hgap : x^2<4*(v+1-u)*v)
    (ht : t ∈ Icc (0:ℝ) 1) : Good x u (t*r) v := by
  have hx : 0<x := by linarith only [hr,h.trace]
  have hm : 0≤t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  refine ⟨h.ang,?_,⟨?_,?_⟩,?_⟩
  · linarith only [h.trace,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hr.le]
  · unfold A
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx.le (mul_nonpos_of_nonneg_of_nonpos ht.1 hr.le)).trans_lt (h.floor hr))
  · apply sub_pos.mp
    change 0<SecWeak.margin x u (t*r) v
    rw [show SecWeak.margin x u (t*r) v=(1-t)*(4*(v+1-u)*v-x^2)+t*SecWeak.margin x u r v+
          t*(1-t)*(r*(1-u))^2 by unfold SecWeak.margin A H;ring]
    exact add_pos_of_pos_of_nonneg (affine_pos (sub_pos.mpr hgap) h.margin ht) (mul_nonneg hm (sq_nonneg _))
  rw [show E x u (t*r) v=(1-t)*(x*(1+v))+t*E x u r v+t*(1-t)*x*u*r^2 by unfold E;ring]
  exact add_pos_of_pos_of_nonneg (affine_pos (mul_pos hx (add_pos zero_lt_one h.gap.bpos)) h.vol ht)
    (mul_nonneg (mul_nonneg (mul_nonneg hm hx.le) h.pos.le) (sq_nonneg _))

theorem Good.reaches (h : Good x u r v) : reached f x u r v ↔ Hopf.approaches f base := by
  rcases lt_or_ge r 0 with hr|hr
  swap;exact h.upper hr
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 ∧ (t*x)^2<4*(v+1-u)*v := by
    have he : (0*x)^2<4*(v+1-u)*v := by
      rw [zero_mul,zero_pow two_ne_zero]; exact mul_pos (mul_pos (by norm_num) (h.floor hr)) h.gap.bpos
    have hc : Continuous (fun t : ℝ => (t*x)^2) := by fun_prop
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      (hc.continuousAt.eventually_lt_const he).filter_mono nhdsWithin_le_nhds] with t ht ht' hh
    exact ⟨⟨ht,le_of_lt ht'⟩,hh⟩
  obtain ⟨t,ht,he⟩ := ht.exists
  have hA := h.shrink hr ht
  have hB := hA.flat (mul_neg_of_pos_of_neg ht.1 hr) he (t:=0) ⟨le_rfl,zero_le_one⟩
  rw [zero_mul] at hB
  have hc (p : ℝ) : Continuous (fun t : ℝ => t*p) := continuous_id.mul continuous_const
  have h₁ := along (f:=f) ht.2 (hc x) continuous_const (hc r) continuous_const
    (fun _ hh => h.shrink hr ⟨ht.1.trans_le hh.1,hh.2⟩)
  have h₂ := along (f:=f) zero_le_one continuous_const continuous_const (hc (t*r)) continuous_const
    (fun _ hh => hA.flat (mul_neg_of_pos_of_neg ht.1 hr) he hh)
  simp only [one_mul,zero_mul] at h₁ h₂
  exact h₁.symm.trans (h₂.symm.trans (hB.upper le_rfl))

theorem Matched.reaches {a b d h : ℝ} (hm : Matched a b h d) :
    Hopf.approaches f (S a b h d) ↔ Hopf.approaches f base := by
  obtain ⟨x,u,r,h,he⟩ := hm.root
  rw [he];exact h.reaches

end Chambers.SecWeak
