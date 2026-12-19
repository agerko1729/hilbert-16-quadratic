import AscendValeLeg261
import SkiesHavenLapse261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open Vale (Pin)
open FourCycles.Confinement (Signed)
open Vale.Germ (W gap)
variable {a:Patch→Plane}
variable (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p))
def shot (a:Patch→Plane) (H:Signed (field (model p)) (vertex p)) (z:Tube):=
  Vale.Germ.W (Vale.Germ.gap a H) (slip z.1.2 z.2,z.1.1)
def seed (p:Params):Tube:=((0,code p),0)
include h ha H
theorem shot_reg:ContDiffAt ℝ 1 (shot a H) (seed p):=by
  have hm:ContDiffAt ℝ 1 (Vale.Germ.W (Vale.Germ.gap a H)) (code p,0):=Vale.Germ.W_smooth (Vale.Germ.gap_reg h ha H) 1
  let F:=fun z:Tube=>(slip z.1.2 z.2,z.1.1)
  have he:F (seed p)=(code p,0):=by simp [F,seed,slip_zero]
  rw [←he] at hm
  exact hm.comp (seed p) (show ContDiffAt ℝ 1 F (seed p) by unfold F slip;fun_prop)
theorem shot_deriv (hg:grade p=0) (hq:0<p.q):deriv (fun t=>shot a H ((0,code p),t)) 0<0:=by
  let F:=fun t:ℝ=>shot a H ((0,code p),t)
  let Z:=fun t:ℝ=>slip (code p) t
  let b:=fun t:ℝ=> -gain p*Vale.small (form (Z t))
  have hm:ContDiffAt ℝ 1 F 0:=(shot_reg h ha H).comp (f:=fun t:ℝ=>((0,code p),t)) 0 (by fun_prop)
  have hF:F 0=0:=by simp [F,shot,slip_zero,root_pos h ha H,hg]
  have he:Z 0=code p:=slip_zero _
  have hc:ContinuousAt Z 0:=by unfold Z slip;fun_prop
  have hj:=hc.tendsto;rw [he] at hj
  have hb:ContinuousAt b 0:=continuousAt_const.mul ((Vale.factors h).1.comp_of_eq hc he)
  have hs:∀ᶠ t in 𝓝 (0:ℝ),F t=t*b t:=by
    filter_upwards [hj.eventually (Vale.Germ.limited_jets h ha H)] with t ht
    have hd:Vale.depth (Z t)=0:=(slip_depth ..).trans (Vale.depth_zero h)
    have hz:Vale.Germ.cap (Z t) 0=Z t:=by rw [←hd,Vale.Germ.cap_back]
    have hv:grade (form (Z t))= -gain p*t:=by rw [show Z t=slip (code p) t from rfl,slip_grade,form_code,hg];ring
    change Vale.Germ.W (Vale.Germ.gap a H) (Z t,0)=t*b t
    rw [(ht h.strength).2,hz,hv];unfold b;ring
  have hw:=Vale.first_limit (hm.differentiableAt one_ne_zero).hasDerivAt hF hb (hs.filter_mono nhdsWithin_le_nhds)
  change deriv F 0<0
  rw [hw];unfold b;rw [he,form_code]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (gain_pos h hq)) (small_pos h)
theorem shot_pass (hg:grade p=0) (hq:0<p.q):
    ∀ᶠ z:Tube in 𝓝 (seed p),Mark (form z.1.2)→Down (form z.1.2) z.1.1→0<z.2→
      Vale.Core (form (slip z.1.2 z.2)) (vertex (form (slip z.1.2 z.2))) z.1.1:=by
  let F:=fun z:Tube=>(z.1.1,slip z.1.2 z.2)
  have hf:Tendsto F (𝓝 (seed p)) (𝓝 (0,code p)):=by
    rw [←show F (seed p)=(0,code p) by simp [F,seed,slip_zero]]
    exact (show Continuous F by unfold F slip;fun_prop).tendsto _
  have hd:=Duets.OneEach.Glow.less (shot_reg h ha H) (shot_deriv h ha H hg hq)
  filter_upwards [hf.eventually (root_core h ha H),continuousAt_fst.eventually (root_zero h ha H),hd]
    with z hz hv hd he hu ht
  have hh:shot a H (z.1,0)=0:=by simp only [shot,slip_zero,hv he hu]
  exact hz ((slip_depth ..).trans (Vale.depth_zero he)) he.strength hu.1.ray.pos ((hd ht).trans_eq hh)
end Chambers.Skies.Median.Haven