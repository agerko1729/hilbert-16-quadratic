import TridentForce261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Confinement One.Stable Ascend
open Offset (Raw)
open Chambers.Affine (sizes)
open Bautin (model)
variable {p:Params} {m:Plane}
open Ascend.Basin (Area axis_zero)
open FourCycles.Oblique (NegativeFrame)
variable (s:NegativeFrame p)

theorem support (h:Area p) (hq:p.q<0) {a b:ℝ} (ha:0<a) (hb:a<b):
    Cx s a<Cx s b ∧ Cx s b-Cx s a ≤ dx s a*(b-a) ∧ Cy s b-Cy s a ≤ dy s a*(b-a):=by
  have hb':=ha.trans hb
  have hr:=sub_pos.mpr (kfast s (h.negative_C hq))
  have hu:=h.pos
  have hv:=h.t_pos
  have hq':=neg_pos.mpr hq
  have hw:=sub_pos.mpr hb
  have hx:Cx s b-Cx s a=(b-a)*(p.k*s.r-1+(-p.q)*p.A*p.t/(a*b)):=by
    unfold Cx;field_simp;ring
  have hx':dx s a*(b-a)-(Cx s b-Cx s a)=(-p.q)*p.A*p.t*(b-a)^2/(a^2*b):=by
    unfold dx Cx;field_simp;ring
  have hy:dy s a*(b-a)-(Cy s b-Cy s a)=p.A*p.t*(b-a)^2/(a^2*b):=by
    unfold dy Cy;field_simp;ring
  exact ⟨sub_pos.mp (by rw [hx];positivity),sub_nonneg.mp (by rw [hx'];positivity),
    sub_nonneg.mp (by rw [hy];positivity)⟩

theorem clearAt (h:Area p) (hq:p.q<0) {y:ℝ} (hy:0<y) (hl:y≤p.A)
    (hz:p.R y=0) (hx:0≤Cx s y) (hv:0≤Cy s y):slope p y≤0:=by
  rcases hl.eq_or_lt with rfl|hl
  · exact h.end_slope.le
  obtain ⟨ha,hb,hc⟩:=support s h hq hy hl
  have hd:p.R p.A≤0:=by
    have ht:=h.alpha
    unfold Params.α at ht
    rw [le_div_iff₀ (add_pos zero_lt_one h.pos),zero_mul,neg_nonneg] at ht;exact ht
  rw [xy s hy.ne'] at hz
  rw [xy s h.pos.ne'] at hd
  have he:0≤(Cx s p.A-Cx s y)*Cy s y+Cx s y*(Cy s p.A-Cy s y):=by
    rcases le_total (Cy s y) (Cy s p.A) with hj|hj
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) hv) (mul_nonneg hx (sub_nonneg.mpr hj))
    linarith only [hd,hz,mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hj)]
  rw [gradient s hy.ne',neg_nonpos]
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hl)
  linarith only [he,mul_le_mul_of_nonneg_right hb hv,mul_le_mul_of_nonneg_left hc hx]

theorem active (h:Area p) (hq:p.q<0) (hg:0≤Oblique.G p s.r)
    {u:Plane} (he:p.field.eval u=0) (hy:0<u.2) (ht:p.field.trace u≤0)
    (hs:p.field.det u<0) (hx:0≤(tilt s u).2):Oblique.G p s.r=0 ∧ (tilt s u).2=0:=by
  obtain ⟨_,hv,hr,hd,hu⟩:=axis_zero h he
  have hj:u.2≤p.A:=by
    rw [hu,Params.h,div_le_iff₀ hy,zero_mul] at ht
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left ht (by linarith))
  have hw:tilt s u=(-Cx s u.2,Cy s u.2):=
    (congrArg (tilt s) (show u=(p.xNull u.2,u.2) from Prod.ext hv rfl)).trans (axis s _)
  rw [hw] at hx ⊢
  have hn:Cx s u.2<0:=by
    by_contra! hh
    rw [hd] at hs
    exact hs.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hy.le)
      (clearAt s h hq hy hj hr hh hx))
  rw [xy s hy.ne'] at hr
  have hc:Cy s u.2=0:=by
    by_contra ha
    linarith only [hr,hg,mul_neg_of_neg_of_pos hn (lt_of_le_of_ne hx (Ne.symm ha))]
  exact ⟨by simpa [hc] using hr,hc⟩
end Chambers.Trident