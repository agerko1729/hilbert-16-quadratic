import RockStack261
import AscendNegative261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
variable {p:DoubleParams} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
theorem cpos (z:p.SmallRegion):0<p.C:=by
  have hq:p.q*(1+p.q)/(1+2*p.q)^2≤0:=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg z.hQ.le (by linarith only [z.hq])) (sq_nonneg _)
  apply pos_of_mul_pos_right (a:=1-p.q) _ (by linarith only [z.hQ])
  have hh:=z.hL
  unfold DoubleParams.L at hh
  linarith only [hh,hq]
theorem scene (z:p.SmallRegion) (hg:m∈p.field.good):Corners.Room (model p) m:=
  ⟨Corners.ChamberTag z.hQ (cpos z) rfl rfl rfl,(field_eval ..).symm.trans hg.1,
    (field_det (model p) m) ▸ good_det hg⟩
theorem weight (h:p.regular) (he:p.field.eval m=0) (hy:m.2≠0):p.field.trace m= -p.A m.2/m.2:=by
  have hv:m.1*m.2+p.chart.g=0:=by
    simpa [DoubleParams.field,Perko.Chart.field,Field.eval,Poly.eval] using congrArg Prod.snd he
  have hx : m.1 = -p.chart.g / m.2 := (eq_div_iff hy).mpr (by linarith)
  rw [←p.damping_eq h hy]
  dsimp only [DoubleParams.field,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy,Perko.Chart.damping]
  rw [hx];ring
structure Upper (p:DoubleParams) : Prop where
  large:p.k < -p.q*p.K
  gain:(p.K*p.L+p.k*p.q*p.V)*(p.K-1)^2 < p.K*(-p.q*p.K-p.k)*p.U
def Sink (p:DoubleParams) (m:Plane):=p.K<m.2 ∧ 0<p.U ∧ p.V<0 ∧ Upper p
def Low (p:DoubleParams) (m:Plane):=m.2∈Ioo 1 p.K ∧ 0<p.U ∧ p.V<0 ∧ 0<p.PL.d
def High (p:DoubleParams) (m:Plane):=m.2∈Ioo 1 p.K ∧ p.U<0 ∧ 0<p.V ∧ 0<p.PH.d
theorem sit (z:p.SmallRegion) (h:Corners.Loaded 2 (model p) m):Sink p m ∨ Low p m ∨ High p m:=by
  have hc:((field (model p)).nest m).encard=2:=congrArg Prod.snd h.full
  have hg:=Corners.positive_mark (n:=2) hc (by decide)
  rw [field_eq] at hc hg
  have hv: p.field.trace m≠0:=by rw [←field_eq,field_trace];exact h.trace
  have hm: m∈p.field.good:=(disk_marks _).subset_good hg
  obtain ⟨x,hx,h₁⟩:=changes hm (horizon p) hv hc false
  obtain ⟨y,hy,h₂⟩:=changes hm (horizon p) hv hc true
  have hs (x:ℝ) (hx:x∈hits p.field m):p.field.FirstHit (markRay m) (launch m x) (launch m x):=by
    simpa only [sub_eq_zero.mp hx.2] using hx.1.hit
  have ha:deriv (rayReturn p.field m) x≤1:=by
    change deriv (Confinement.delta p.field m) x≤0 at h₁
    rwa [delta_eq hx.1 hm.1,sub_nonpos] at h₁
  have hb:1≤deriv (rayReturn p.field m) y:=by
    change 0≤deriv (Confinement.delta p.field m) y at h₂
    rwa [delta_eq hy.1 hm.1,sub_nonneg] at h₂
  rcases ChamberNegative.active_rows z hm.1 h.pos hx.1.pos hy.1.pos (hs x hx) (hs y hy) ha hb with hh|⟨ht,hh|hh⟩
  · obtain ⟨ha,hb,hc,hd⟩:=ChamberNegativeHigh.single_high z hm.1 hh.1 hx.1.pos (hs x hx) ha
    exact .inl ⟨hh.1,ha,hb,hc,hd⟩
  · exact .inr (.inl ⟨ht,hh⟩)
  exact .inr (.inr ⟨ht,hh⟩)
end Chambers.Rock