import RockChart261
import JettyChart261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
variable {f:Coeff} {l u r:ℝ}
theorem Roof.hyp (h:Roof p m) (hc:0<p.C) (ht:tr p.make m≠0)
    (ha:2≤((field p.make).hyperbolicNest m).encard):Corners.Loaded 2 p.make m:=by
  let F:=field p.make
  have hv:F.hyperbolicNest m⊆F.nest m:=fun _ hg=>hg.1
  have he:(F.nest m).encard=2:=le_antisymm h.ceiling (ha.trans (encard_mono hv))
  have hm:m∈F.good:=(disk_marks _).subset_good (Corners.positive_mark (n:=2) he (by decide))
  have hh:F.T (1,0)=0:=by simp [F,field,Raw.make,Field.T,Field.quad,Poly.quad,Poly.eval]
  have hu:Corners.Room p.make m:=⟨Corners.ChamberTag h.right hc rfl rfl rfl,(field_eval ..).symm.trans hm.1,(good_det hm).trans_eq (field_det ..)⟩
  have hr:F.hyperbolicNest m=F.nest m:=((Affine.nest_finite _ _).subset hv).eq_of_subset_of_encard_le hv (he.le.trans ha)
  have hn:¬neutral p.make:=by
    apply Capture.nonneutral_of_hyperbolic
    intro G hG
    have h₁:G∈F.nest m:=strong_orbit hG hm.1 hh ((field_trace ..).trans_ne ht) (hu.surround hG)
    rw [←hr] at h₁
    exact h₁.2
  refine ⟨h.live hc ht hn he.ge,hu.zero,h.high,ht,?_⟩
  rw [Affine.sizes,hu.all,he];rfl
theorem double_pair {p:DoubleParams} (hp:p.SmallRegion) (hm:0<m.2) (ht:p.field.trace m≠0)
    (hg:m∈p.field.good) (ha:Switch p.field m l u) (hb:Switch p.field m r x) (hu:u≤r):
    Corners.Loaded 2 (model p) m:=by
  have hz:=castp hp hm
  have he:tr (pos p).make m≠0:=by rwa [mp,←field_trace,field_eq]
  exact hz.check (cpos hp) he hg (test (f:=(pos p).make) hg (horizon p) he hz.ceiling (bendp hp hm hg.1) ha hb hu)
theorem source_pair {p:Params} (hp:LeastSide p) (hm:0<m.2) (ht:0<p.field.trace m)
    (hg:m∈p.field.good) (ha:Switch p.field m l u) (hb:Switch p.field m r x) (hu:u≤r):
    Corners.Loaded 2 (Bautin.model p) m:=by
  have hz:=castn hp hm ht
  have he:tr (neg p).make m≠0:=by rw [mn,←field_trace,model_field];exact ht.ne'
  have hc:0<p.C:=by
    have hv:=hp.theta
    rw [Jetty.Dock.theta_eq] at hv
    exact (Jetty.Dock.lower_pos (by linarith only [hp.left]) hp.right).trans (sub_pos.mp hv)
  exact hz.check hc he hg (test (f:=(neg p).make) hg (horiz p) he hz.ceiling (bendn hp hm ht hg) ha hb hu)
end Chambers.Rock