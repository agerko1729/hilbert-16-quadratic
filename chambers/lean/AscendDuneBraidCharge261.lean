import AscendDuneBraidPressure261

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
namespace Braid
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
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Pitch (rate rate_cont rate_pos shadows)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

open Joint (Maps)
open FourCycles.Variation (restored dilated dilated_rate_general)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ} {u:Flight p}

def forceDir (p:Params) (σ:Plane):Point:=Joint.pure p - (b₀ p + κ p*σ.1) • bias - (κ p*σ.2) • shear
def correction (p:Params) (U:ℝ→ℝ) (z:Plane):= -dilated p z - κ p * U z.2
def potential (p:Params) (J:Maps) (β:Point) (σ:Plane) (U:ℝ→ℝ) (t:ℝ):=
  J.weight p β t*(correction p U (J.run β t)-FourCycles.wedge (p.field.eval (J.run β t)) (J.column β (forceDir p σ) t))
def cost (p:Params) (σ:Plane) (U:ℝ→ℝ) (z:Plane):=
  (σ.1+σ.2*z.2+deriv U z.2 - (1+2*p.q)*U z.2/z.2)*(p.field.eval z).2 - force p z.2 (U z.2)

theorem derivative (h:Joint.Regular J p D β) (w:Sun p) (hb:β.2=base p)
    (ht:t∈Icc 0 (J.time β)) (hu:DifferentiableAt ℝ U (J.run β t).2):
    HasDerivAt (potential p J β σ U) (J.weight p β t*(-κ p)*cost p σ U (J.run β t)) t:=by
  have he:=h.columnD ht (forceDir p σ)
  have hs:=h.solution ht
  have hw:=h.weightD ht
  rw [hb,original] at he hs hw
  have ha:=(dilated_rate_general ⟨w.pos,w.left⟩ hs).fun_neg
  have hU:=(hu.hasDerivAt.comp t hs.snd).const_mul (κ p)
  apply (hw.fun_mul ((ha.fun_sub hU).fun_sub (Retention.variation_rate p.field hs he))).congr_deriv
  rw [Load.trace_split (w) _ (h.upper t ht)]
  simp only [cost,force,restored,Joint.Regular.vector,forceDir,Joint.pure,bias,shear,FourCycles.wedge,Params.t]
  dsimp;ring

theorem pressure_pos (h:Joint.Regular J p D β) (w:Sun p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:0<κ p)
    (hU:∀t∈Icc 0 (J.time β),DifferentiableAt ℝ U (J.run β t).2 ∧ cost p σ U (J.run β t)<0):
    0<col D (forceDir p σ) β:=by
  let F:=potential p J β σ U
  have hd {t:ℝ} (ht:t∈Icc 0 (J.time β)):0<deriv F t:=by
    unfold F
    rw [(derivative (σ:=σ) h w hb ht (hU t ht).1).deriv]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos hk)) (hU _ ht).2
  have ht:=h.period_pos
  have hh:F 0<F (J.time β):=strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hh=>(differentiableAt_of_deriv_ne_zero (hd hh).ne').continuousAt.continuousWithinAt)
    (fun _ hh=>hd (interior_subset hh)) ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
  have h₀:J.run β 0=J.sec β:=h.start.self_of_nhds
  simp only [F,potential,h.terminal hz (forceDir p σ),h.closed hz,Joint.Regular.weight_zero,
    Basin.weighted_unit h hz he,h₀,one_mul,hb,original] at hh
  have hv:0<col D (forceDir p σ) β*J.normal p β:=by
    unfold col Maps.normal
    rw [hb,original]
    unfold FourCycles.wedge at hh ⊢
    dsimp at hh ⊢
    linarith only [hh]
  exact pos_of_mul_pos_left hv h.orientation.le

theorem raw_estimate (h:Joint.Regular J p D β) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:0<κ p) (hs:col D (forceDir p σ) β=0)
    (hu:Port p V σ) (hl:0<L) (hr:p.A<R)
    (hc:∀t∈Icc 0 (J.time β),(J.run β t).2∈Ioo L R ∧ (p.field.eval (J.run β t)).2<V (J.run β t).2):
    I p V σ (pole p) L<I p V σ (pole p) R:=by
  by_contra! hn
  let g:=fun _ : ℝ=>I p V σ (pole p) R
  let U:=M p V σ g
  have hT:∀t∈Icc 0 (J.time β),DifferentiableAt ℝ U (J.run β t).2 ∧ cost p σ U (J.run β t)<0:=by
    intro t ht
    let z:=J.run β t
    let y:=z.2
    obtain ⟨hy,hQ⟩:=hc _ ht
    have hv:0<y:=hl.trans hy.1
    have hP:=hu.pos _ hv
    have hF:0<force p y (U y):=hu.thrust hl hr hn hy
    have hd:HasDerivAt U (B p V y*U y+y*(1+y)/V y-(σ.1+σ.2*y)+W p V y*0) y:=hu.MD hv (hasDerivAt_const ..)
    refine ⟨hd.differentiableAt,?_⟩
    have hh:cost p σ U z=force p y (U y)*((p.field.eval z).2-V y)/V y:=by
      unfold cost
      change (σ.1+σ.2*y+deriv U y-(1+2*p.q)*U y/y)*(p.field.eval z).2 - force p y (U y)=_
      rw [hd.deriv]
      unfold B force;field_simp;ring
    exact hh.trans_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hF (sub_neg.mpr hQ)) hP)
  exact (pressure_pos h hu.side hb hz he hk hT).ne' hs

theorem estimate (u:Flight p) (h:Joint.Regular J p D β) (w:Sun p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:0<κ p) (hw:p.q<1/2) (hv:0<σ.1) (h₁:0≤σ.2) (hs:col D (forceDir p σ) β=0):
    ∃L R,0<L ∧ L≤stop p σ ∧ p.A<R ∧ I p (Pitch.rate u) σ (pole p) L < I p (Pitch.rate u) σ (pole p) R:=by
  have hr:Port p (Pitch.rate u) σ:=⟨w,hw,fun _=>Pitch.rate_cont u,fun _=>rate_pos u,hv,h₁⟩
  let f:=fun t:ℝ=>(J.run β t).2
  have hf:ContinuousOn f (Icc 0 (J.time β)):=fun _ ht=>(h.solution ht).continuousAt.snd.continuousWithinAt
  obtain ⟨l,hl,hL⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.period_pos.le) hf
  obtain ⟨r,_,hR⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.period_pos.le) hf
  let L:=min (f l/2) (stop p σ)
  let R:=max (f r) p.A+1
  have hp:0<f l:=h.upper _ hl
  have hL':0<L:=lt_min (half_pos hp) hr.wide.1
  have hR':p.A<R:=(le_max_right (f r) p.A).trans_lt (lt_add_one _)
  refine ⟨L,R,hL',min_le_right ..,hR',raw_estimate h hb hz he hk hs hr hL' hR' ?_⟩
  intro t ht
  exact ⟨⟨((min_le_left _ _).trans_lt (half_lt_self hp)).trans_le (hL ht),
    ((hR ht).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩,shadows u h hb hz t ht⟩

end Braid
end Chambers.Ascend.Dune
