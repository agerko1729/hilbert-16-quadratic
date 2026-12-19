import JettyShut261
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
def sliding (v:Input) (x:Base):Input:=(((v.1.1.1,x),v.1.2+v.2⁻¹ • (v.1.1.2-x)),v.2)
theorem same (v:Input):sliding v v.1.1.2=v:=by simp [sliding]
theorem same_step (v:Input) (ht:0<v.2) (x:Base):step (sliding v x)=step v:=by
  apply Prod.ext
  · rfl
  change x+v.2 • (v.1.2+v.2⁻¹ • (v.1.1.2-x))=v.1.1.2+v.2 • v.1.2
  rw [smul_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul];abel
def Seal (a:Patch→Plane) (J:ℝ) (v:Patch):Prop:=
  (form v).field.trace (a v)<0 ∧ Core (form v) (a v) J ∧ ¬Above (form v) (a v) J
theorem deny (h:∀ᶠ z in 𝓝 (first p e),advance a J z):
    ∀ᶠ v in 𝓝 (first p e),0<v.2 → Seal a J (step v) → ClosedSide a v.1.1 J:=by
  filter_upwards [eventually_eventually_nhds.mpr h] with v hv ht hs
  have hc:Continuous (sliding v):=by unfold sliding;fun_prop
  have hr:Tendsto (sliding v) (𝓝 v.1.1.2) (𝓝 v):=by simpa only [same] using hc.tendsto v.1.1.2
  filter_upwards [hr.eventually hv] with x hx r hr h
  have hk:=hx r hr h ht
  rw [same_step v ht x] at hk
  exact hs.2.2 (hk hs.1 hs.2.1)
theorem repin (h:Pin p m a):∀ᶠ v in 𝓝 (code p),Pin (form v) (a v) a:=by
  have ht:Tendsto (fun v:Patch=>(v,a v)) (𝓝 (code p)) (𝓝 (code p,m)):=by
    simpa only [h.point,id_eq] using (continuousAt_id.prodMk h.smooth.continuousAt).tendsto
  filter_upwards [h.smooth.eventually_analyticAt,eventually_eventually_nhds.mpr h.trueAt,
    ht.eventually (eventually_eventually_nhds.mpr h.only)] with v hv hz ha
  exact ⟨rfl,hv,hz,ha⟩
end Chambers.Jetty