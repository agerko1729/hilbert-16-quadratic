import AscendDuneKnitEnd261
import AscendDuneGladeSummit261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Sap
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "origin" => Knit.origin
variable {L R:ℝ}

structure Pole (p:Params):Prop extends Good p where
  zero:p.α=0
  angle:p.θ<0
theorem Pole.rest (h:Pole p):Rest p:=h.toGood.rest h.zero
theorem Pole.zeroTrace (h:Pole p):FourCycles.Confinement.ZeroTrace (field (model p)) (vertex p):=
  Chambers.Hopf.zeroTrace ((trace ..).symm.trans h.rest.weak) ((determinant ..).symm.trans_gt h.rest.positive)
theorem Pole.near (h:Pole (param v)):∀ᶠw in 𝓝 v,w.2.2.2=0→ Pole (param w):=by
  have he:ContinuousAt (fun w:Shelf.Site=>(param w).θ) v:=by
    have hq:0<v.1.1:=h.left
    have hk:0<1-v.1.1:=h.toSun.k_pos
    unfold Params.θ Params.k Shelf.form;fun_prop (disch:=positivity)
  filter_upwards [h.toGood.near,he.eventually_mem (Iio_mem_nhds h.angle)] with w hg hs hh
  exact ⟨hg,(hg.sheet hh).pole,hs⟩
structure Design (p:Params) where
  weak:Pole p
  mark:Shelf.Site→Plane
  point:mark (codeP p)=vertex p
  reg:AnalyticAt ℝ mark (codeP p)
  solved:∀ᶠw in 𝓝 (codeP p),(param w).field.eval (mark w)=0
  single:∀ᶠu in 𝓝 (codeP p,vertex p),(param u.1).field.eval u.2=0→mark u.1=u.2
theorem exists_design (h:Pole p):Nonempty (Design p):=by
  obtain ⟨a,ha,hr,hz,hu⟩:=Shelf.branch (v:=codeP p) (b:=vertex p) h.left h.pos
    (by simpa using h.rest.zero) (by simpa using h.rest.positive)
  exact ⟨⟨h,a,ha,hr,hz,hu⟩⟩
namespace Design
variable (a:Design p) (H:Signed (field (model p)) (vertex p))
def site (v:Vars):=(model (param (frame v)),a.mark (frame v))
def args (v:Vars):=(Hopf.data (a.site v),v.1.2)
def gap (v:Vars):=Signed.gap H (a.args v)
theorem site_base:a.site (origin (stem p))=(model p,vertex p):=by
  rw [site,frame_origin a.weak.rest,Shelf.recover,a.point]
theorem args_base:a.args (origin (stem p))=FourCycles.Confinement.origin (field (model p)) (vertex p):=by
  rw [args,a.site_base];rfl
theorem frame_tends (a:Design p):Tendsto frame (𝓝 (origin (stem p))) (𝓝 (codeP p)):=by
  rw [←frame_origin a.weak.rest];exact frame_reg.continuous.continuousAt
theorem site_tends:Tendsto a.site (𝓝 (origin (stem p))) (𝓝 (model p,vertex p)):=by
  have he:=((Shelf.works (v:=codeP p) a.weak.left).prodMk a.reg.continuousAt).tendsto.comp a.frame_tends
  rw [Shelf.recover,a.point] at he;exact he
theorem args_reg:AnalyticAt ℝ a.args (origin (stem p)):=by
  have ha:=a.reg
  have hd:=Shelf.smooth (v:=codeP p) a.weak.left
  rw [←frame_origin a.weak.rest] at ha hd
  have he:a.args=(fun z:Vars=>((FourCycles.Flow.coefficients (param (frame z)).field,a.mark (frame z)),z.1.2)):=by
    funext z;simp [args,site,Hopf.data,model_field]
  rw [he]
  exact ((hd.prod ha).comp frame_reg.contDiffAt.analyticAt).prod (analyticAt_snd.comp analyticAt_fst)
theorem smooth:Smooth (a.gap H) (origin (stem p)):=fun _=>
  ((Signed.gap_analytic H).comp_of_eq a.args_reg a.args_base).contDiffAt
theorem physical:∀ᶠ v in 𝓝 (origin (stem p)),0<v.1.2→
    HasRay (param (frame v)).field (a.mark (frame v)) v.1.2 ∧
      Δ (param (frame v)) (a.mark (frame v)) v.1.2=v.1.2*a.gap H v:=by
  have ht:=a.args_reg.continuousAt.tendsto
  rw [a.args_base] at ht
  filter_upwards [ht.eventually (FourCycles.Confinement.Hopf.hasRay H (a.weak.zeroTrace)),
    ht.eventually (Signed.physical H),a.frame_tends.eventually a.solved] with v hg hh he hv
  have h₀: (field (a.site v).1).eval (a.site v).2=0:=by simp only [site,model_field];exact he
  simp only [args,Hopf.data,FourCycles.Flow.field_coefficients] at hg hh
  simpa only [site,args,Hopf.data,FourCycles.Flow.field_coefficients,model_field,gap,Duets.D,FourCycles.Confinement.delta]
    using And.intro (hg h₀ hv) (hh hv h₀)
def base (v:Key):=param (put v 0)

theorem weak_mark:∀ᶠz in 𝓝 (stem p),Pole (base z) ∧ a.mark (put z 0)=vertex (base z):=by
  have he:=a.frame_tends.comp (show ContinuousAt origin (stem p) by unfold Knit.origin;fun_prop).tendsto
  have hh:Pole (param (codeP p)):=by simpa using a.weak
  have hu:0<(a.mark (codeP p)).2:=by rw [a.point];exact a.weak.pos
  filter_upwards [he.eventually hh.near,he.eventually a.solved,
    he.eventually (a.reg.continuousAt.snd.eventually_mem (Ioi_mem_nhds hu))] with z hw hz hu
  have h:Pole (base z):=hw rfl
  exact ⟨h,h.toSun.upper_eq h.pure (m:=vertex (base z)) h.pos h.rest.zero hu hz⟩
theorem at_mark:∀ᶠv in 𝓝 (origin (stem p)),vel (a.site v).1 (a.site v).2=0:=
  (a.frame_tends.eventually a.solved).mono (fun _ he=>(evalu ..).symm.trans he)
end Design
end Sap
end Arch

end Chambers.Ascend.Dune
