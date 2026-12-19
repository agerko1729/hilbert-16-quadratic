import JettyStable261
import SimpleLimit261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
open Ascend.Basin (Index δ)
open Ascend.Basin.Vale (Core Above Pin)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {a:Patch→Plane}
open Ascend (Base)
open Crest.Transfer (Input step first advance)
variable {z:Patch} {e:Base}
def land (m:Plane) (J:ℝ):Set Space:=(fun t=>Lift.up (launch m t)) '' Icc 0 J
def screen (a:Patch→Plane) (J:ℝ):Set (Patch×Space):={v | ∀ r≥J,∀ h:Cross (form v.1) (a v.1) r,
    affine v.2∉Set.range h.L.z}
theorem shield (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2) (ha:Pin p m a) (hj:Core p m J):
    ∃ S:Set Space,IsOpen S ∧ land m J⊆S ∧ ∀ᶠ v in 𝓝 (code p),∀ x∈S,(v,x)∈screen a J:=by
  have hl:IsCompact (land m J):=isCompact_Icc.image (Lift.continuous_up.comp (by unfold launch;fun_prop))
  have hv:{code p} ×ˢ land m J⊆interior (screen a J):=by
    rintro ⟨q,x⟩ ⟨he,⟨t,ht,hx⟩⟩
    change q=code p at he
    change Lift.up (launch m t)=x at hx
    subst q; subst x
    let y:=Lift.up (launch m t)
    let G:Patch×Space→Crest.Chart×Plane:=fun z=>((z.1,a z.1),affine z.2-a z.1)
    have hc:ContinuousAt G (code p,y):=by
      have hf:ContinuousAt (fun z:Patch×Space=>a z.1) (code p,y):=ha.smooth.continuousAt.comp_of_eq continuousAt_fst rfl
      exact (continuousAt_fst.prodMk hf).prodMk (((chart_cont (up_pos (launch m t))).comp_of_eq continuousAt_snd rfl).sub hf)
    have he:G (code p,y)=((code p,m),launch 0 t):=by simp [G,y,ha.point,Ascend.Basin.Turn.launch_shift]
    apply mem_interior_iff_mem_nhds.mpr
    have hh:=Crest.exclude hp hm hy hj ht
    rw [←he] at hh
    filter_upwards [hc.eventually hh] with v hv r hr h hz
    exact hv r hr h ⟨_,hz,rfl⟩
  obtain ⟨A,D,hA,hD,hB,hL,hh⟩:=generalized_tube_lemma isCompact_singleton hl isOpen_interior hv
  refine ⟨D,hD,hL,?_⟩
  filter_upwards [hA.mem_nhds (hB (mem_singleton _))] with v hv x hx
  exact interior_subset (hh ⟨hv,hx⟩)
end Chambers.Jetty