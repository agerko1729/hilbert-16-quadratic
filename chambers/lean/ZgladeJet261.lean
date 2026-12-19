import ZgladeScene261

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
open FourCycles.Focus.General (D4 mode F4 F6 F8)
namespace Design
variable (a:Design p) (H:Signed (field (model p)) (vertex p))
theorem jet:
    ∀ᶠ v in 𝓝 (stem p), (∀ i<2, RootsChart.coeff i (fun r => a.gap H ((v,r),0))=0) ∧
      W (a.gap H) (v,0)=Chambers.Hopf.pref (model (base v),vertex (base v)) 2 *
        (Chambers.Hopf.first (model (base v)) (vertex (base v))/8) := by
  have hc : ContinuousAt origin (stem p) := by unfold Knit.origin;fun_prop
  have he := (a.site_tends.comp hc.tendsto).eventually (Chambers.Hopf.jet_form H)
  filter_upwards [he,a.weak_mark] with v he hh
  let r := base v
  let w := (model r,vertex r)
  have hg : a.site (origin v)=w := by
    change (model (base v),a.mark (put v 0))=w
    rw [hh.2]
  change ∀ n c d, _ at he
  simp only [Function.comp_apply,hg] at he
  have h₀ : vel w.1 w.2=0 := (evalu _ _).symm.trans hh.1.rest.zero
  have hv := hh.1.zeroTrace
  let Q := mode (field w.1) w.2
  have hc (i : ℕ) : RootsChart.coeff i (fun r => a.gap H ((v,r),0))=Chambers.Hopf.jet H w i := by
    rw [←hg];rfl
  have hm : Chambers.Hopf.first (model r) (vertex r)/8=D4 Q := by
    change 8*D4 Q/8=D4 Q;ring
  rw [W_coeff,hc,hm]
  by_cases hd : D4 Q=0
  · have hq : Chambers.Hopf.first (model r) (vertex r)=0 := by linarith only [hm,hd]
    by_cases hw:Focused.strength r=5
    · let k:=hh.1
      have hf:Focused r:=⟨⟨k.range,k.left,k.toSun.k_pos,k.zero,k.angle,k.away⟩,k.rest.positive⟩
      obtain ⟨he₂,h₃⟩:=hf.third hq hw
      have hs:=he _ _ _ (F8 Q hd he₂) h₃.ne h₀ hv
      constructor
      · intro i hi
        rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
      rw [hs 2 (by decide),zero_pow (by decide),zero_mul,hd,mul_zero]
    have hsec:Chambers.Hopf.second (model r) (vertex r)≠0:=left_ne_zero_of_mul
      (hh.1.rest.second hq (mul_self_pos.mpr (sub_ne_zero.mpr (Ne.symm hw)))).ne'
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


def shift (p : Params) (t : ℝ) : Vars := ((stem p,0),t)
def heightY (t : ℝ) := (a.site (shift p t)).2.2

theorem y_base : a.heightY 0=p.A := by
  change (a.site (origin (stem p))).2.2=p.A
  rw [a.site_base];rfl

theorem y_reg : DifferentiableAt ℝ a.heightY 0 := by
  have hd : DifferentiableAt ℝ (shift p) 0 := by unfold shift;fun_prop
  have hh := ((a.args_reg.differentiableAt.comp 0 hd).fst.snd.snd)
  exact hh

theorem y_test : ∀ᶠ t in 𝓝 (0:ℝ), p.R (a.heightY t)= -t ∧
    tr (a.site (shift p t)).1 (a.site (shift p t)).2=p.h (a.heightY t) := by
  have ht : ContinuousAt (shift p) 0 := by unfold shift;fun_prop
  have hh:Good (param (codeP p)):=by simpa using a.weak.toGood
  filter_upwards [ht.eventually a.at_mark,ht.eventually (a.frame_tends.eventually hh.near)] with t he hg
  let u := frame (shift p t)
  have hz:=station hg.toSun ((evalu (param u) (a.mark u)).trans he)
  have hy : (param u).R (a.heightY t)=p.R (a.heightY t)+t := by
    unfold Params.R
    change p.q*p.xNull _^2+(1-p.A+_)*p.xNull _+p.C*_^2+p.e*_+(ceiling p p.A p.e+t)=_
    rw [a.weak.rest.ceiling];ring
  have hv : (param u).R (a.heightY t)=0 := hz.2.2.1
  exact ⟨by linarith only [hy,hv],(trace _ _).symm.trans hz.2.2.2.2⟩
theorem y_positive : 0<deriv a.heightY 0 := by
  have hA := a.weak.pos
  have hz := (station a.weak.toSun a.weak.rest.zero).2.2.2.1
  have hpos := a.weak.rest.positive
  rw [hz] at hpos
  have hs : FourCycles.Confinement.slope p p.A<0 := neg_of_mul_pos_right hpos (neg_nonpos.mpr hA.le)
  have hh : HasDerivAt p.R (FourCycles.Confinement.slope p p.A) (a.heightY 0) := by
    rw [a.y_base];exact FourCycles.Confinement.slope_deriv p hA.ne'
  have hd := hh.comp 0 a.y_reg.hasDerivAt
  have he : p.R ∘ a.heightY =ᶠ[𝓝 0] (fun t => -t) := a.y_test.mono fun _ h => h.1
  have ht := hd.unique ((hasDerivAt_id' (0:ℝ)).fun_neg.congr_of_eventuallyEq he)
  exact pos_of_mul_neg_right (ht.trans_lt (by norm_num)) hs.le

theorem margin : 0<M (a.gap H) (origin (stem p)) := by
  let T := fun t => Signed.timeOf H (a.args (shift p t))
  have hT : 0<T 0 := by
    change 0<Signed.timeOf H (a.args (origin (stem p)))
    rw [a.args_base,Signed.time_base]
    exact (a.weak.zeroTrace).Tpos
  have hd : DifferentiableAt ℝ (shift p) 0 := by unfold shift;fun_prop
  have htd : DifferentiableAt ℝ T 0 := by
    have hh := (Signed.time_analytic H).differentiableAt
    rw [←a.args_base] at hh
    exact (hh.comp _ a.args_reg.differentiableAt).comp 0 hd
  have hf : (fun t => a.gap H (shift p t)) =ᶠ[𝓝 0]
      (fun t => Real.exp ((a.heightY t-p.A)*((1+a.heightY t)/a.heightY t/2*T t))-1) := by
    filter_upwards [a.y_test,hd.continuousAt.eventually a.at_mark,
      (a.site_tends.comp hd.continuousAt.tendsto).eventually (Hopf.gap_zero H (a.weak.zeroTrace))]
      with t hh hz hg
    change Signed.gap H (Hopf.rad (a.site (shift p t)))=_
    simp only [Function.comp_apply] at hg
    rw [(hg hz).2,hh.2,Params.h]
    change Real.exp ((_ - _)*(1+_)/_/2*T t)-1=_
    ring_nf
  let g := fun t => (1+a.heightY t)/a.heightY t/2*T t
  have hg : 0<g 0 := by
    unfold g
    rw [a.y_base]
    have := a.weak.pos
    positivity
  have hg' : DifferentiableAt ℝ g 0 := by
    have hy := a.y_reg
    have h₀ : a.heightY 0≠0 := by rw [a.y_base];exact a.weak.pos.ne'
    unfold g;fun_prop
  have hh := ((((a.y_reg.hasDerivAt.sub_const p.A).fun_mul hg'.hasDerivAt).exp).sub_const 1)
  have hm := (hh.congr_of_eventuallyEq hf).deriv
  simp only [a.y_base,sub_self,zero_mul,add_zero,Real.exp_zero,one_mul] at hm
  change 0<dslope (fun t => a.gap H (shift p t)) 0 0
  rw [dslope_same,hm]
  exact mul_pos a.y_positive hg

theorem regular:ContDiffAt ℝ 2 (Knit.D (a.gap H)) (origin (stem p)):=
  ((W_smooth (a.smooth H) 2).comp (origin (stem p)) contDiffAt_fst).div
    (M_smooth (a.smooth H) 2) (a.margin H).ne'
theorem physical_norm:∀ᶠ v in 𝓝 (origin (stem p)),0<v.1.2→
    HasRay (param (frame v)).field (a.mark (frame v)) v.1.2 ∧
    Δ (param (frame v)) (a.mark (frame v)) v.1.2=
      v.1.2*M (a.gap H) v*yard (Knit.D (a.gap H)) v:=by
  filter_upwards [a.physical H,(M_smooth (a.smooth H) 1).continuousAt.eventually_ne (a.margin H).ne',
    Knit.factor ((a.jet H).mono (fun _ h=>h.1))] with v hv he hu hr
  refine ⟨(hv hr).1,?_⟩
  rw [(hv hr).2,hu]
  unfold yard Knit.D;field_simp
end Design
end Sap
end Arch

end Chambers.Ascend.Dune
