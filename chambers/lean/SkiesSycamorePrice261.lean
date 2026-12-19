import SkiesSycamoreTip261
/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendClockSection261

/-! The return map through the actual mark also has
a regular tube on a moving section when the mark is
weak. The loop construction adapts SectionTransfer. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
variable {p : Params} {a : Base → Plane} {x : ℝ} (v : Raw p a x)

include v in
theorem Raw.on_launch (hp : p.saddleRange) : ∃ m:Maps, m.sec=sect a ∧ Regular m p (gapD p a) (loc p x) := by
  obtain ⟨L,hT,hL⟩ := v.loop
  obtain ⟨w⟩ := window v hT hL
  let m : Maps := ⟨w.flow,v.time,sect a⟩
  have hpos : 0<v.T := v.pos
  have ht {t : ℝ} (ht : t∈Icc 0 (m.time (loc p x))) : t∈Icc 0 (3*v.T) :=
    ⟨ht.1,ht.2.trans (show v.T≤3*v.T by linarith)⟩
  refine ⟨m,rfl,v.pos,v.section_smooth,v.dtime,v.disp.contDiffAt,w.ode.mono (fun _ h => h.1),w.returns,?_,?_,?_,?_⟩
  · change 0< -wedge (p.field.eval (launch (a (base p)) x)) (fderiv ℝ (sect a) (loc p x) rad)
    rw [v.tangent]
    have he := (Saddle.chart p).ray_up v.zero v.upper v.positive
    simpa [wedge] using he
  · intro t h
    change 0<(w.flow (t,loc p x)).2
    rw [w.agrees t (ht h)]
    obtain ⟨d⟩ := Saddle.arcs_of_positive hp L
      ⟨0,by rw [hL];simpa [Raw.start,sect,loc,launch] using v.upper⟩
    exact d.pos _
  · exact fun t h => w.smooth t (ht h)
  intro t h
  filter_upwards [continuousAt_snd.eventually w.ode,
    continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds (w.in_range (ht h)))] with z hz hh
  exact hz.2 _ hh

end Chambers.Ascend.Joint

open Set Filter Function
open scoped Topology
namespace Chambers.Skies.Median.Haven.Sycamore
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open ChamberWeakBound (X)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

open Yew (pull)
theorem witness (h:Area p) (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0):∃r,y<r∧WitnessRoot p r:=by
  have he:0<well p 1:=by rw [well_val p zero_lt_one,one_pow,one_mul];exact h.R_one
  have hc:Continuous (well p):=by unfold well;fun_prop
  obtain ⟨r,hr,hz⟩:=intermediate_value_Icc hy.2.le hc.continuousOn ⟨hv.le,he.le⟩
  have hs:=hy.1.trans_le hr.1
  refine ⟨r,hr.1.lt_of_ne fun he=>hv.ne (he.symm ▸ hz),hs,hr.2.lt_of_ne fun e=>he.ne' (e ▸ hz),?_⟩
  rw [well_val p hs] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs.ne')
theorem less (h:Area p) (hq:0<p.q) (hy:y∈Ioo (0:ℝ) 1) {r:ℝ} (hr:y<r):0<part p y∧part p y<share p r:=by
  have he:0<share p y:=div_pos hy.1 (add_pos h.pos hy.1)
  have hh:share p y<1/3:=(div_lt_iff₀ (add_pos h.pos hy.1)).mpr (by linarith only [h.large,hy.2])
  have hk:share p y<share p r:=(div_lt_div_iff₀ (add_pos h.pos hy.1) (add_pos h.pos (hy.1.trans hr))).mpr
    (by linarith only [mul_lt_mul_of_pos_left hr h.pos])
  unfold Basin.part
  constructor
  · exact mul_pos he (by linarith only [h.high,hh])
  linarith only [mul_pos he (show 0<2*p.q+share p y by linarith only [he,hq]),hk]
def price (D:Point→ℝ) (p:Params) (u:Point) (e:ℝ):=(col D (Joint.pure p) u-b₀ p*col D bias u-κ p*e*col D shear u)/(κ p*col D bias u)
theorem price_eq (hk:0<κ p) (hb:0<col D bias u):col D (pull p (price D p u e) e) u=0:=by
  simp only [Yew.pull,Basin.compete,col,map_sub,map_smul,smul_eq_mul]
  change col D (Joint.pure p) u-(b₀ p+κ p*price D p u e)*col D bias u-κ p*e*col D shear u=0
  unfold price;field_simp;ring
theorem price_high (hm:Regular m p D u) (hp:Area p) (hq:0<p.q) (hk:0<κ p)
    (hu:u.2=base p) (hz:D u=0) (hr:col D rad u=0) (hb:0<col D bias u)
    (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0):0<part p y∧part p y<price D p u 0:=by
  obtain ⟨r,hy',hg⟩:=witness hp hy hv
  obtain ⟨hl,hh⟩:=less hp hq hy hy'
  refine ⟨hl,hh.trans_le ((le_div_iff₀ (mul_pos hk hb)).mpr ?_)⟩
  linarith only [witness_comparison hm hp hg hu hz hr]
end Chambers.Skies.Median.Haven.Sycamore