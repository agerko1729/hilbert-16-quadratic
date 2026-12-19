import AscendDuneKnitDesign261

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

namespace Knit
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth coeff)
open FlatSheet (divided)
variable {L R:ℝ}

open FourCycles.Focus.General (D4 mode F4 F6)
namespace Design
variable (a:Design p) (H:Signed (field (model p)) (vertex p))
theorem jet:
    ∀ᶠ v in 𝓝 (stem p), (∀ i<2, RootsChart.coeff i (fun r => a.gap H ((v,r),0))=0) ∧
      W (a.gap H) (v,0)=Chambers.Hopf.pref (model (base v),vertex (base v)) 2 *
        (Chambers.Hopf.first (model (base v)) (vertex (base v))/8) := by
  have hc : ContinuousAt origin (stem p) := by unfold origin;fun_prop
  have he := (a.site_tends.comp hc.tendsto).eventually (Chambers.Hopf.jet_form H)
  filter_upwards [he,a.weak_mark] with v he hh
  let r := base v
  let w := (model r,vertex r)
  have hg : a.site (origin v)=w := by
    change (model (base v),a.mark (put v 0))=w
    rw [hh.2]
  change ∀ n c d, _ at he
  simp only [Function.comp_apply,hg] at he
  have h₀ : vel w.1 w.2=0 := (evalu _ _).symm.trans hh.1.zero
  have hv := FlatSheet.focus_trace hh.1
  let Q := mode (field w.1) w.2
  have hc (i : ℕ) : RootsChart.coeff i (fun r => a.gap H ((v,r),0))=Chambers.Hopf.jet H w i := by
    rw [←hg];rfl
  have hm : Chambers.Hopf.first (model r) (vertex r)/8=D4 Q := by
    change 8*D4 Q/8=D4 Q;ring
  rw [W_coeff,hc,hm]
  by_cases hd : D4 Q=0
  · have hq : Chambers.Hopf.first (model r) (vertex r)=0 := by linarith only [hm,hd]
    by_cases hr : Focused.strength r=5
    · obtain ⟨hu,hv'⟩ := hh.1.third hq hr
      have hs := he _ _ _ (FourCycles.Focus.General.F8 Q hd hu) hv'.ne h₀ hv
      constructor
      · intro i hi
        rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
      rw [hs 2 (by decide),zero_pow (by decide),zero_mul,hd,mul_zero]
    have hsec : Chambers.Hopf.second (model r) (vertex r)≠0 := by
      have hq' := hh.1.q
      have ha := hh.1.range.1
      have hk : 0<Focused.strength r := by unfold Focused.strength;positivity
      rw [Chambers.Hopf.second,model_field,hh.1.oscillator,hh.1.sliced hq,FourCycles.Focus.General.D6_slice]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hk.ne' (sub_ne_zero.mpr (Ne.symm hr))) (hh.1.phase_pos hq).ne') (by norm_num)
    have hs := he _ _ _ (F6 Q hd) hsec h₀ hv
    constructor
    · intro i hi
      rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
    rw [hs 2 (by decide),zero_pow (by decide),zero_mul,hd,mul_zero]
  have hs := he _ _ _ (F4 Q) hd h₀ hv
  constructor
  · intro i hi
    rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
  simpa using hs 2 (by decide)


def cap (p:Params) (v:Base):Shelf.Site:=((p.q,p.C),v.1,v.2.1,Ascend.height p v)
@[simp] theorem cap_fit (p:Params) (v:Base):param (cap p v)=fit p v:=Shelf.recover (fit p v)
@[simp] theorem cap_base (p:Params):cap p (Ascend.base p)=codeP p:=rfl
theorem cap_reg (p:Params):ContDiff ℝ ⊤ (cap p):=by unfold cap Ascend.height Ascend.ceiling;fun_prop
def flat:FlatSheet.Mark p where
  focus:=focused a.weak
  range:=a.weak.toSun.large a.weak.angle
  map v:=a.mark (cap p v)
  base:=a.point
  analytic:=a.reg.comp_of_eq (cap_reg p).contDiffAt.analyticAt (cap_base p)
  zero:=by
    have h:Tendsto (cap p) (𝓝 (Ascend.base p)) (𝓝 (codeP p)):=(cap_reg p).continuous.tendsto _
    filter_upwards [h.eventually a.solved] with v hv
    rw [←cap_fit];exact hv
  single:=by
    have h:Tendsto (fun u:Base×Plane=>(cap p u.1,u.2)) (𝓝 (Ascend.base p,vertex p)) (𝓝 (codeP p,vertex p)):=
      (((cap_reg p).continuous.comp continuous_fst).prodMk continuous_snd).tendsto _
    filter_upwards [h.eventually a.single] with w hw he
    rw [←cap_fit] at he;exact hw he
theorem cap_coords (p:Params) (v:Plane) (r t:ℝ):
    cap p (FlatSheet.coords p ((v,r),t))=put ((p.q,p.C),v) t:=by
  simp [cap,put,FlatSheet.coords,FlatSheet.sheetBase,Ascend.height]
theorem flat_gap (v:Plane) (r t:ℝ):a.flat.gap H ((v,r),t)=a.gap H ((((p.q,p.C),v),r),t):=by
  unfold FlatSheet.Mark.gap gap FlatSheet.Mark.args args FlatSheet.Mark.site site frame flat
  dsimp only
  rw [←cap_fit,cap_coords]
theorem margin:0<M (a.gap H) (origin (stem p)):=by
  have hh:=a.flat.margin_positive H
  have he:(fun t=>a.flat.gap H ((FlatSheet.axis p,0),t))=(fun t=>a.gap H ((stem p,0),t)):=
    funext fun _=>a.flat_gap H _ _ _
  change 0<dslope (fun t=>a.flat.gap H ((FlatSheet.axis p,0),t)) 0 0 at hh
  rw [he] at hh
  exact hh
theorem lower (hs:Hopf.first (model p) (vertex p)=0):
    W (a.gap H) (stem p,0)=0 ∧ deriv (fun t=>W (a.gap H) (tilt (stem p) t,0)) 0<0:=by
  have he (v:Plane):FlatSheet.W (a.flat.gap H) (v,0)=W (a.gap H) (((p.q,p.C),v),0):=by
    simp only [FlatSheet.W_coeff,W_coeff,a.flat_gap]
  have hh:=a.flat.down_all H hs
  simp only [he] at hh
  exact hh
end Design
end Knit
end Arch

end Chambers.Ascend.Dune
