import AscendDuneSillStage261
import AscendDuneSillCue261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

open Braid (Facet)
open Arch.Knit (key put)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (read p,(0:ℝ))

def speed (z:Base×ℝ):=fderiv ℝ (next r d) z (0,1)
variable {z:Base×ℝ}
theorem next_D (hz:DifferentiableAt ℝ (next r d) z):
    HasDerivAt (fun t=>next r d (z.1,t)) (speed r d z) z.2:=
  hz.hasFDerivAt.comp_hasDerivAt_of_eq z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl
theorem speed_reg (h:Facet p m x):ContinuousAt (speed r d) home:=
  ((next_reg r d h).fderiv.continuousAt.clm_apply continuousAt_const)
theorem speed_head (hz:DifferentiableAt ℝ (next r d) z):
    (speed r d z).1=d.1 ∧ (speed r d z).2.1=d.2.1:=by
  have ht:=next_D r d hz
  have hf (a b:ℝ):HasDerivAt (fun t=>a+t*b) b z.2:=by simpa only [one_mul] using ((hasDerivAt_id' z.2).mul_const b).const_add a
  have h₁:HasDerivAt (fun t=>z.1.1+t*d.1) (speed r d z).1 z.2:=ht.fst
  have h₂:HasDerivAt (fun t=>z.1.2.1+t*d.2.1) (speed r d z).2.1 z.2:=ht.snd.fst
  exact ⟨h₁.unique (hf ..),h₂.unique (hf ..)⟩
theorem transport {v:ℝ→Base} {t:ℝ} {d:Base} (h:HasDerivAt v d t) (w:Sun (body p (v t))):
    HasDerivAt (fun s=>Ascend.base (body p (v s))) (speedF (body p (v t)) d) t:=by
  let c:=body p (v t)
  let F:=fun u=>Ascend.base (body p u)
  have hf:DifferentiableAt ℝ F (v t):=by simp only [F,Ascend.base,body,frame,Shelf.form];fun_prop
  have hl:HasDerivAt (line c d) d 0:=by
    unfold line
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (read c)
  have he:line c d 0=v t:=by rw [line_zero,read_body w]
  have hh:=hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl he.symm
  have hx:=hh.unique (derivative w d)
  exact (hf.hasFDerivAt.comp_hasDerivAt t h).congr_deriv hx
theorem linear (p:Params) (a:ℝ) (d:Base):speedF p (a • d)=a • speedF p d:=by
  ext <;>simp [speedF,ed,jd] <;> ring
theorem speed_eq (h:Facet p m x) (hh:col a.thread.val (0,speedF p d) (loc p x)=0):speed r d home=d:=by
  have he:Sun (game r d home):=by rw [game₀ r d h];exact h.toSun
  let F:=fun t=>base (game r d (read p,t))
  let q:=speed r d home
  have hg:HasDerivAt F (speedF (game r d home) q) 0:=transport (next_D r d (next_reg r d h).differentiableAt) he
  have hp:F 0=base p:=by simp only [F,game₀ r d h]
  rw [game₀ r d h] at hg
  have ht:Tendsto (fun t:ℝ=>(read p,t)) (𝓝 0) (𝓝 home):=tendsto_const_nhds.prodMk_nhds tendsto_id
  have hj:ContinuousAt (fun t=>edge r d (read p,t)) 0:=(edge_reg r d h).continuousAt.tendsto.comp ht
  have hc:∀ᶠy in 𝓝 (0:ℝ),∃m,Facet (fit p (F y)) m (edge r d (read p,y)):=(ht.eventually (bends r d h)).mono fun _ hu=>⟨_,hu⟩
  have hv:=Braid.tangent k h hg hp hj (edge₀ r d h) hc
  have hw:0<col a.thread.val bias (loc p x):=a.thread.push h.toSun h.edge h.flat (Load.light _ 0 1 (by simp))
  obtain ⟨h₁,h₂⟩:q.1=d.1∧q.2.1=d.2.1:=speed_head r d (next_reg r d h).differentiableAt
  have hk:((0,speedF p q):Point)=(0,speedF p d)+(q.2.2-d.2.2) • bias:=by
    ext <;>simp [speedF,ed,jd,bias,h₁,h₂];ring
  simp only [hk,col,map_add,map_smul,smul_eq_mul] at hv
  have hx:(q.2.2-d.2.2)*col a.thread.val bias (loc p x)=0:=by unfold col at hh ⊢;linarith only [hv,hh]
  exact Prod.ext h₁ (Prod.ext h₂ (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')))

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
