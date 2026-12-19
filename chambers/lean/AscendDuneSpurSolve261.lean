import AscendDuneSpurStem261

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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

variable {D:Point→ℝ}{d z:Point}
abbrev Pg:=Point×ℝ
def rank (D:Point→ℝ) (d z:Point):=col (slope D) (adj D d z) z
theorem adj_reg (h:AnalyticAt ℝ D z) (hb:0<col D bias z):AnalyticAt ℝ (adj D d) z:=
  analyticAt_const.sub (((Motion.col_reg h _).div (Motion.col_reg h _) hb.ne').smul analyticAt_const)
theorem rank_reg (h:AnalyticAt ℝ D z) (hb:0<col D bias z):AnalyticAt ℝ (rank D d) z:=by
  have hs:ContDiffAt ℝ ω (fderiv ℝ (slope D)) z:=((Motion.col_reg h _).contDiffAt (n:=ω)).fderiv_right (by simp)
  exact (hs.clm_apply ((adj_reg h hb).contDiffAt)).analyticAt
theorem rank_eq (h:AnalyticAt ℝ D (atp p x)) (hb:0<col D bias (atp p x)):
    rank D d (atp p x)*col D bias (atp p x)=Joint.diffAt p D d x:=by
  rw [rank,slope,crossCol h,Motion.Q_symm h,adj]
  unfold Joint.diffAt Motion.Q
  simp only [map_sub,map_smul,smul_eq_mul]
  field_simp
  <;> ring

structure Film (D:Point→ℝ) (d z:Point) where
  lift:Pg→ℝ
  smooth:AnalyticAt ℝ lift (z,0)
  zero:lift (z,0)=0
  hit:∀ᶠv in 𝓝 (z,0),D (Motion.travel d bias lift v)=0
  same:∀ᶠu in 𝓝 z,D u=0→lift (u,0)=0

theorem film (h:AnalyticAt ℝ D z) (he:D z=0) (hb:0<col D bias z) (d:Point):Nonempty (Film D d z):=by
  let f:=fun v:Pg×ℝ=>v.1.1+v.1.2 • d+v.2 • bias
  have hs:ContDiff ℝ ω f:=by unfold f;fun_prop
  have hv:f ((z,0),0)=z:=by simp [f]
  have hh:AnalyticAt ℝ (D ∘ f) ((z,0),0):=h.comp_of_eq hs.contDiffAt.analyticAt hv
  have hd:HasDerivAt (fun t=>f ((z,0),t)) bias 0:=by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const bias).const_add z
  obtain ⟨L,hL,h₀,ht,hU⟩:=solve hh
    ((h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hv.symm).deriv.trans_ne hb.ne')
  have hf:(D ∘ f) ((z,0),0)=0:=by simp [hv,he]
  rw [hf] at ht hU
  refine ⟨⟨L,hL,h₀,ht,?_⟩⟩
  have hc:ContinuousAt (fun u:Point=>((u,(0:ℝ)),(0:ℝ))) z:=by fun_prop
  filter_upwards [hc.eventually hU] with u hu hh
  exact hu (by simpa [f] using hh)

namespace Film
variable (k:Film D d z)
def atF:=Motion.travel d bias k.lift
def S:=slope D ∘ k.atF
theorem at₀:k.atF (z,0)=z:=by simp [atF,Motion.travel,k.zero]
theorem reg:AnalyticAt ℝ k.atF (z,0):=
  (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)).add (k.smooth.smul analyticAt_const)
theorem regS (h:AnalyticAt ℝ D z):AnalyticAt ℝ k.S (z,0):=
  (Motion.col_reg h _).comp_of_eq k.reg k.at₀

theorem vel (h:AnalyticAt ℝ D z) (hb:0<col D bias z):HasDerivAt (fun t=>k.atF (z,t)) (adj D d z) 0:=by
  let g:=fun t:ℝ=>(z,t)
  have hd:HasDerivAt g (0,1) 0:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  let c:=fderiv ℝ k.lift (z,0) (0,1)
  have hc:HasDerivAt (k.lift ∘ g) c 0:=k.smooth.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  have hu:HasDerivAt (fun t=>k.atF (z,t)) (d+c • bias) 0:=by
    simpa [atF,Motion.travel,g] using ((((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z).fun_add (hc.smul_const bias))
  have he:(fun t=>D (k.atF (z,t)))=ᶠ[𝓝 0](fun _=>0):=hd.continuousAt.eventually k.hit
  have hw:col D (d+c • bias) z=0:=
    (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu k.at₀.symm).unique
      ((hasDerivAt_const ..).congr_of_eventuallyEq he)
  have hp:col D d z/col D bias z= -c:=by
    apply (div_eq_iff hb.ne').mpr
    simp only [col,map_add,map_smul,smul_eq_mul] at hw ⊢
    linarith only [hw]
  simpa [adj,hp] using hu
end Film

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
