import AscendDunePitchStart261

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

namespace Pitch
open Dune.Course (integral)
variable {L R σ:ℝ} {V:ℝ→ℝ}

open Joint (Maps)
open FourCycles.Variation (restored dilated dilated_rate_general)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ} {u:Flight p}

def forceDir (p:Params) (σ:ℝ):Point:=Joint.pure p - (b₀ p + κ p*σ) • bias
def correction (p:Params) (U:ℝ→ℝ) (z:Plane):= -dilated p z - κ p * U z.2
def potential (p:Params) (J:Maps) (β:Point) (σ:ℝ) (U:ℝ→ℝ) (t:ℝ):=
  J.weight p β t*(correction p U (J.run β t)-FourCycles.wedge (p.field.eval (J.run β t)) (J.column β (forceDir p σ) t))
def cost (p:Params) (σ:ℝ) (U:ℝ→ℝ) (z:Plane):=
  (σ+deriv U z.2 - (1+2*p.q)*U z.2/z.2)*(p.field.eval z).2 - force p z.2 (U z.2)

theorem derivative (h:Joint.Regular J p D β) (w:LargerSide p) (hb:β.2=base p)
    (ht:t∈Icc 0 (J.time β)) (hu:DifferentiableAt ℝ U (J.run β t).2):
    HasDerivAt (potential p J β σ U) (J.weight p β t*(-κ p)*cost p σ U (J.run β t)) t:=by
  have he:=h.columnD ht (forceDir p σ)
  have hs:=h.solution ht
  have hw:=h.weightD ht
  rw [hb,original] at he hs hw
  have ha:=(dilated_rate_general ⟨w.pos,w.left⟩ hs).fun_neg
  have hU:=(hu.hasDerivAt.comp t hs.snd).const_mul (κ p)
  apply (hw.fun_mul ((ha.fun_sub hU).fun_sub (Retention.variation_rate p.field hs he))).congr_deriv
  rw [Load.trace_split (sky w) _ (h.upper t ht)]
  simp only [cost,force,restored,Joint.Regular.vector,forceDir,Joint.pure,bias,FourCycles.wedge,Params.t]
  dsimp;ring

theorem pressure_neg (h:Joint.Regular J p D β) (w:LargerSide p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:κ p<0)
    (hU:∀t∈Icc 0 (J.time β),DifferentiableAt ℝ U (J.run β t).2 ∧ cost p σ U (J.run β t)<0):
    col D (forceDir p σ) β<0:=by
  let F:=potential p J β σ U
  have hd {t:ℝ} (ht:t∈Icc 0 (J.time β)):deriv F t<0:=by
    unfold F
    rw [(derivative (σ:=σ) h w hb ht (hU t ht).1).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (neg_pos.mpr hk)) (hU _ ht).2
  have ht:=h.period_pos
  have hh:F (J.time β)<F 0:=strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hh=>(differentiableAt_of_deriv_ne_zero (hd hh).ne).continuousAt.continuousWithinAt)
    (fun _ hh=>hd (interior_subset hh)) ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
  have h₀:J.run β 0=J.sec β:=h.start.self_of_nhds
  simp only [F,potential,h.terminal hz (forceDir p σ),h.closed hz,Joint.Regular.weight_zero,
    Basin.weighted_unit h hz he,h₀,one_mul,hb,original] at hh
  have hv:col D (forceDir p σ) β*J.normal p β<0:=by
    unfold col Maps.normal
    rw [hb,original]
    unfold FourCycles.wedge at hh ⊢
    dsimp at hh ⊢
    linarith only [hh]
  exact neg_of_mul_neg_left hv h.orientation.le

theorem choice (h:Joint.Regular J p D β) (w:LargerSide p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:κ p<0):
    ∃σ>0,col D (forceDir p σ) β=0:=by
  have ha:col D (forceDir p 0) β<0:=by
    apply pressure_neg (U:=fun _=>0) h w hb hz he hk
    intro t ht
    have hu:=h.upper t ht
    exact ⟨differentiableAt_const _,by simp [cost,force];positivity⟩
  have hu:0<col D bias β:=Load.positive h (sky w) hb (Load.light _ 0 1 (by simp)) hz he
  let σ:=col D (forceDir p 0) β / (κ p*col D bias β)
  have hh:=mul_neg_of_neg_of_pos hk hu
  refine ⟨σ,div_pos_of_neg_of_neg ha hh,?_⟩
  have ht:σ*(κ p*col D bias β)=col D (forceDir p 0) β:=div_mul_cancel₀ _ hh.ne
  simp only [forceDir,col,map_sub,map_smul,smul_eq_mul] at ht ⊢
  linarith only [ht]
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
