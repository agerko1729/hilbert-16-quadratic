import ZephyrCliffBend261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}
open Skies.Median.Haven.Hazel (pushes bare)
local notation "DataV" => Skies.Median.Haven.Hazel.Data
open Course (Lift)
open Plateau (Permit Head)
variable {k:Base}
open Basin (Mark Patch)
open Basin.Vale (Pin)
open FourCycles.Confinement (Signed HasRay)
variable {a:Patch→Plane}

def fitPin (a:Patch→Plane) (v:ChartZ):=0<(a (patch v)).2∧(param v).field.eval (a (patch v))=0
theorem fitPin.eq (he:fitPin a v) (h:Good (param v)) (hy:0<m.2) (hm:(param v).field.eval m=0):m=a (patch v):=
  h.toSun.upper_eq h.pure he.1 he.2 hy hm
variable (h:Air p) (w:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p))
include h w ha H
theorem falls (hk:Direction p k):∀ᶠq:ℝ×(ChartZ×ℝ) in 𝓝 (0,codeP p,0),0<q.2.2→
    bend a H (q.1,path k q.2.1 q.2.2)<bend a H (q.1,q.2.1):=by
  let F:=fun q:(ℝ×ChartZ)×ℝ=>(q.1.1,path k q.1.2 q.2)
  have hF:ContDiff ℝ 1 F:=by unfold F path;fun_prop
  have h₀:F ((0,codeP p),0)=(0,codeP p):=by simp [F]
  have hr:=bend_reg h w ha H
  rw [←h₀] at hr
  have hc:=hr.comp _ hF.contDiffAt
  have he:(fun t:ℝ=>(bend a H ∘ F) ((0,codeP p),t))=(fun t:ℝ=>(codeP p).2.2.2-t*k.2.2):=by ext t;simp [F,bend,path]
  have hd:deriv (fun t:ℝ=>(bend a H ∘ F) ((0,codeP p),t)) 0<0:=by
    rw [he,(((hasDerivAt_id' (0:ℝ)).mul_const k.2.2).const_sub _).deriv,one_mul]
    exact neg_neg_of_pos hk.sink
  have hu:=Basin.Vale.signed_c₁ (b:=false) hc hd
  have hh:Continuous (fun q:ℝ×(ChartZ×ℝ)=>((q.1,q.2.1),q.2.2)):=by fun_prop
  filter_upwards [(hh.tendsto (0,codeP p,0)).eventually hu] with q h ht
  have he:=sub_neg.mp (h ht)
  simpa only [Function.comp_apply,F,start] using he
theorem zone (hk:Direction p k):∃L>0,∀ᶠq in 𝓝 (codeP p,0),
    fitPin a q.1∧fitPin a (path k q.1 q.2)∧(∀r∈Ioc 0 L,0<q.2→Δ (param q.1) (a (patch q.1)) r<0→
    Δ (param (path k q.1 q.2)) (a (patch (path k q.1 q.2))) r<0):=by
  have hh:Tendsto (fun q:ChartZ×ℝ=>path k q.1 q.2) (𝓝 (codeP p,0)) (𝓝 (codeP p)):=by
    simpa only [start] using (path_reg k).continuous.tendsto (codeP p,0)
  have hs:∀ᶠv in 𝓝 (codeP p),fitPin a v:=by
    have hc:= (patch_reg (v:=codeP p) (by simpa using h.toSun)).continuousAt.tendsto
    rw [patch_start] at hc
    have hd:0<(a (Basin.code p)).2:=by rw [ha.point];exact h.pos
    exact hc.eventually ((ha.smooth.continuousAt.snd.eventually_const_lt hd).and ha.trueAt)
  have hu:Tendsto (fun q:ℝ×(ChartZ×ℝ)=>(q.1,path k q.2.1 q.2.2)) (𝓝 (0,codeP p,0)) (𝓝 (0,codeP p)):=
    continuousAt_fst.tendsto.prodMk_nhds (hh.comp continuousAt_snd.tendsto)
  have hj:ContinuousAt (fun q:ℝ×(ChartZ×ℝ)=>(q.1,q.2.1)) (0,codeP p,0):=by fun_prop
  have hW:=sound h w ha H
  obtain ⟨T,hT,S,hS,he⟩:=mem_nhds_prod_iff.mp ((falls h w ha H hk).and ((hj.eventually hW).and (hu.eventually hW)))
  obtain ⟨l,r,hr,hj⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  refine ⟨r/2,half_pos hr.2,?_⟩
  filter_upwards [hS,continuousAt_fst.eventually hs,hh.eventually hs] with q hq ht hu
  refine ⟨ht,hu,fun x hx hv hX=>?_⟩
  have hx':x∈T:=hj ⟨hr.1.trans hx.1,hx.2.trans_lt (half_lt_self hr.2)⟩
  obtain ⟨hG,hI,hO⟩:=he (show (x,q)∈T×ˢ S from ⟨hx',hq⟩)
  exact (hO hx.1).mpr ((hG hv).trans ((hI hx.1).mp hX))
end Chambers.Ascend.Dune.Zephyr.Cliff