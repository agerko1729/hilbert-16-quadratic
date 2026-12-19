import TridentNames261
import TridentClock261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles (Params Loop)
open ChamberFlightRadius (euclid)
open ChamberFlightPeriod (offset)
open Ascend.Basin (Area code form Patch Parcel)
variable {p:Params} {m:Plane} {r:ℝ}

def qualifies (p:Params) (m:Plane) (r:ℝ) (z:Plane):Prop:=
    0≤z.2 ∧ 0≤Y p z ∧ r≤euclid (z-m)
theorem slow (h:Area p) (hq:p.q<0) (hg:0<G p) (he:p.field.eval m=0)
    (hy:0<m.2) (hd:0<p.field.det m) (hr:0<r) {z:Plane} (hz:qualifies p m r z)
    (hu:p.field.eval z=0):0<p.field.trace z:=by
  have hp:=lt_of_le_of_ne hz.1 (Ascend.Basin.axis_zero h hu).1.symm
  have hs:p.field.det z<0:=by
    by_contra! hs
    have hh:=h.same hu he hp hy hs hd.le
    have ha:=hz.2.2
    rw [hh,sub_self] at ha
    exact hr.not_ge (by simpa [euclid] using ha)
  by_contra! hs'
  obtain ⟨s⟩:=FourCycles.Oblique.negative_frame h.low hq h.theta
  have hn:=names s (h.negative_C hq)
  exact (hn.1 ▸ hg).ne' (active s h hq (hn.1 ▸ hg.le) hu hp hs' hs ((hn.2.2 z) ▸ hz.2.1)).1
def test (p:Params) (z:Plane) (d:ℝ):=euclid (p.field.eval z)^2+d*p.field.trace z-d^2
abbrev Input:=((Patch×Plane)×ℝ)×Plane
theorem point (h:Area p) (hq:p.q<0)
    (safe:∀ z,qualifies p m r z → p.field.eval z=0 → 0<p.field.trace z) (z:Plane):
    ∀ᶠ w:Input in 𝓝 (((code p,m),0),z),
    0≤w.1.2 → qualifies (form w.1.1.1) w.1.1.2 r w.2 → 0≤test (form w.1.1.1) w.2 w.1.2:=by
  let x:Input:=(((code p,m),0),z)
  have hp:1+2*p.q≠0:=h.bank.ne'
  have hc:ContinuousAt (fun w:Input=>(w.1.1.1,w.2)) x:=by fun_prop
  have hu:ContinuousAt (fun w:Input=>Y (form w.1.1.1) w.2) x:=
    (cont_data h hq z).2.2.comp_of_eq hc rfl
  by_cases hz:qualifies p m r z
  swap
  · unfold qualifies at hz
    rw [not_and_or,not_and_or] at hz
    rcases hz with he|he|he
    · filter_upwards [(show ContinuousAt (fun w:Input=>w.2.2) x by fun_prop).eventually_lt_const
        (lt_of_not_ge he)] with w hw _ hw'
      exact (hw.not_ge hw'.1).elim
    · filter_upwards [hu.eventually_lt_const (lt_of_not_ge he)] with w hw _ hw'
      exact (hw.not_ge hw'.2.1).elim
    have hf:ContinuousAt (fun w:Input=>euclid (w.2-w.1.1.2)) x:=by unfold euclid;fun_prop
    filter_upwards [hf.eventually_lt_const (lt_of_not_ge he)] with w hw _ hw'
    exact (hw.not_ge hw'.2.2).elim
  have ht:ContinuousAt (fun w:Input=>(form w.1.1.1).field.trace w.2) x:=by
    unfold form FourCycles.Field.trace FourCycles.Poly.dx FourCycles.Poly.dy Params.field;fun_prop
  by_cases he:p.field.eval z=0
  · have h' := (show ContinuousAt (fun w:Input=>w.1.2) x by fun_prop).eventually_lt ht (safe z hz he)
    filter_upwards [h'] with w hw hd _
    unfold test
    linarith only [sq_nonneg (euclid ((form w.1.1.1).field.eval w.2)),mul_le_mul_of_nonneg_left hw.le hd]
  have he':0<test p z 0:=by
    simp only [test,zero_mul,add_zero,zero_pow (by decide:2≠0),sub_zero,ChamberFlightRadius.euclid_sq]
    exact Affine.sq_pos he
  have hf:ContinuousAt (fun w:Input=>test (form w.1.1.1) w.2 w.1.2) x:=by
    have hv:ContinuousAt (fun w:Input=>(form w.1.1.1).field.eval w.2) x:=by
      unfold form FourCycles.Field.eval FourCycles.Poly.eval Params.field;fun_prop (disch:=assumption)
    have hw:ContinuousAt (fun w:Input=>w.1.2) x:=by fun_prop
    exact (((((hv.fst.pow 2).add (hv.snd.pow 2)).sqrt).pow 2).add (hw.mul ht)).sub (hw.pow 2)
  filter_upwards [hf.eventually_const_lt he'] with w hw _ _
  exact hw.le
end Chambers.Trident