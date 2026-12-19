import SkiesYewRoom261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Yew
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {A B y:ℝ}

open Larch.Dent (cuff cuff_D)
variable {s t d e a:ℝ} {v:Flight p}
def taper (a y:ℝ):=cuff y/(cuff y+cuff (a-y))
def band (a y:ℝ):=2*(max y 0*cuff (a-y)+cuff y*max (a-y) 0)/(cuff y+cuff (a-y))^2
theorem cuff_pos (z:ℝ):0≤cuff z:=by
  unfold cuff;rcases le_total z 0 with h|h
  · rw [max_eq_right h,mul_zero]
  rw [max_eq_left h];exact mul_nonneg h h
theorem cuff_hi {z:ℝ} (hz:0<z):0<cuff z:=mul_pos hz (hz.trans_le (le_max_left _ _))
theorem cuff_sum (ha:0<a) (y:ℝ):0<cuff y+cuff (a-y):=by
  rcases lt_or_ge 0 y with h|h
  · exact add_pos_of_pos_of_nonneg (cuff_hi h) (cuff_pos _)
  exact add_pos_of_nonneg_of_pos (cuff_pos _) (cuff_hi (sub_pos.mpr (h.trans_lt ha)))
theorem tangent (ha:0<a) (y:ℝ):HasDerivAt (taper a) (band a y) y:=by
  have hh:=(cuff_D _).comp y ((hasDerivAt_const y a).fun_sub (hasDerivAt_id' y))
  apply ((cuff_D y).fun_div ((cuff_D y).fun_add hh) (cuff_sum ha y).ne').congr_deriv
  simp only [band,comp_apply];ring
theorem band_cont (ha:0<a):Continuous (band a):=by
  unfold band
  apply Continuous.div _ _ (fun y=>pow_ne_zero _ (cuff_sum ha y).ne') <;>unfold cuff <;>fun_prop
theorem level (ha:0<a) (y:ℝ):taper a y∈Icc 0 1∧0≤band a y:=by
  have h:=cuff_sum ha y
  refine ⟨⟨div_nonneg (cuff_pos _) h.le,(div_le_one h).mpr (le_add_of_nonneg_right (cuff_pos _))⟩,?_⟩
  have hu:=cuff_pos y;have hv:=cuff_pos (a-y)
  unfold band;positivity
theorem closed (hy:y≤0):taper a y=0∧band a y=0:=by simp [taper,band,cuff,max_eq_right hy]
theorem full (ha:0<a) (hy:a≤y):taper a y=1∧band a y=0:=by
  have hh:cuff (a-y)=0:=by simp [cuff,max_eq_right (sub_nonpos.mpr hy)]
  simp [taper,band,hh,max_eq_right (sub_nonpos.mpr hy),(cuff_hi (ha.trans_le hy)).ne']
namespace Room
variable (h:Room v d e)
def height (y:ℝ):=(y-h.s)*(h.t-y)
def slope (y:ℝ):=h.s+h.t-2*y
theorem grade (y:ℝ):HasDerivAt h.height (h.slope y) y:=by
  apply (((hasDerivAt_id' y).sub_const _).fun_mul ((hasDerivAt_const y _).fun_sub (hasDerivAt_id' y))).congr_deriv
  unfold slope;ring
theorem away (hy:y∉Ioo h.s h.t):h.height y≤0:=by
  rw [mem_Ioo,not_and_or,not_lt,not_lt] at hy
  rcases hy with e|e
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr (e.trans h.far.le))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.far.le.trans e)) (sub_nonpos.mpr e)
theorem margin:∃a>0,∀y∈Icc h.s h.t,h.height y<a→
    h.r*(1+y)<debt v d e y∧h.slope y*h.line.b y<0:=by
  have ht:∀ᶠa in 𝓝 (0:ℝ),∀y∈Icc h.s h.t,h.height y<a→
      h.r*(1+y)<debt v d e y∧h.slope y*h.line.b y<0:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    by_cases hg:y∈Ioo h.s h.t
    · have hc:Continuous (fun z:ℝ×ℝ=>h.height z.2-z.1):=by unfold height;fun_prop
      have he:0<h.height (0,y).2-(0,y).1:=by simpa [height] using mul_pos (sub_pos.mpr hg.1) (sub_pos.mpr hg.2)
      exact ((hc.continuousAt (x:=(0,y))).eventually_const_lt he).mono fun z hz hh=>(hz.not_gt (sub_neg.mpr hh)).elim
    have he:=h.pos.trans_le hy.1
    have hd:=h.side y he hg
    have hs:h.slope y*h.line.b y<0:=by
      rcases hy.1.eq_or_lt with rfl|hl
      · exact mul_neg_of_pos_of_neg (by unfold slope;linarith only [h.far]) h.line.low
      have he:y=h.t:=hy.2.eq_or_lt.resolve_right fun e=>hg ⟨hl,e⟩
      rw [he];exact mul_neg_of_neg_of_pos (by unfold slope;linarith only [h.far]) h.line.high
    have hu:ContinuousAt (fun y:ℝ=>h.slope y*h.line.b y) y:=
      (show ContinuousAt h.slope y by unfold slope;fun_prop).mul (h.line.rate y he).continuousAt
    have hq:=((show ContinuousAt (fun x:ℝ=>h.r*(1+x)) y by fun_prop).eventually_lt (regular v he).2 hd).and (hu.eventually_lt_const hs)
    exact ((continuous_snd.tendsto (0,y)).eventually hq).mono fun _ hz _=>hz
  exact ((show ∀ᶠa in 𝓝[>] (0:ℝ),0<a from self_mem_nhdsWithin).and (ht.filter_mono nhdsWithin_le_nhds)).exists
end Room
end Chambers.Skies.Median.Haven.Yew