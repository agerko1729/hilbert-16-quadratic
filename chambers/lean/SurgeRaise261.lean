import SurgeCove261
import AscendTilt261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
namespace Push
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u:E}
def rising (g:E×ℝ→ℝ) (v:E×ℝ):=ContinuousAt g v ∧ 0<deriv (fun t=>g (v.1,t)) v.2
theorem spread {g:E×ℝ→ℝ} (h:AnalyticAt ℝ g (u,0)) (hd:0<deriv (fun t=>g (u,t)) 0):
    ∀ᶠv in 𝓝 (u,0),rising g v:=by
  have he (v:E×ℝ) (hv:AnalyticAt ℝ g v):deriv (fun t=>g (v.1,t)) v.2=fderiv ℝ g v (0,1):=
    (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)) rfl).deriv
  have hp:0<fderiv ℝ g (u,0) (0,1):=(he (u,0) h) ▸ hd
  have ht:ContinuousAt (fun v=>fderiv ℝ g v (0,1)) (u,0):=h.fderiv.continuousAt.clm_apply continuousAt_const
  filter_upwards [h.eventually_analyticAt,ht.eventually_const_lt hp] with v hc hd
  exact ⟨hc.continuousAt,hd.trans_eq (he v hc).symm⟩
theorem higher {g:E×ℝ→ℝ} (ht:0<t) (hf:∀s∈Icc 0 t,rising g (u,s)):g (u,0)<g (u,t):=by
  have hh:StrictMonoOn (fun s=>g (u,s)) (Icc 0 t):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro s hs
      exact ((hf s hs).1.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
    exact fun s hs=>(hf s (interior_subset hs)).2
  exact hh ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
theorem openPair {L:ℝ} {k:E×ℝ→Key} {P:E×ℝ→Prop} (hb:k (u,0)=((f,m),x)) (ha:AnalyticAt ℝ k (u,0))
    (he:(field f).eval m=0) (hx:x∈hits (field f) m) (hd:deriv (Confinement.delta (field f) m) x=0)
    (hm:L*iteratedDeriv 2 (Confinement.delta (field f) m) x<0)
    (hw:0<deriv (fun t=>land L (k (u,t))) 0) (hf:∀ᶠw in 𝓝 (u,0),P w):
    ∃T>0,∀ᶠv in 𝓝 u,passage (k (v,0))=0→∀t∈Ioc 0 T,P (v,t) ∧ Divided (k (v,t)):=by
  have hs:AnalyticAt ℝ (land L ∘ k) (u,0):=analyticAt_const.mul ((passes he hx.1).1.comp_of_eq ha hb)
  have hj:Tendsto k (𝓝 (u,0)) (𝓝 ((f,m),x)):=hb ▸ ha.continuousAt.tendsto
  obtain ⟨T,hT,h⟩:=Motion.duration ((hf.and (hj.eventually (coast he hx hd hm))).and (spread hs hw))
  refine ⟨T,hT,?_⟩
  filter_upwards [h] with v hv hb t ht
  have h₁:=(hv t (Ioc_subset_Icc_self ht)).1
  refine ⟨h₁.1,h₁.2 ?_⟩
  have h₂:=higher ht.1 (fun s hs=>(hv s ⟨hs.1,hs.2.trans ht.2⟩).2)
  simpa only [comp_apply,land,hb,mul_zero] using h₂
end Push
end Fold
end Chambers.Rock.Surge