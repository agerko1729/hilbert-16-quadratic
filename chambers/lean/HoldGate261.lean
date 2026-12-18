import HoldShade261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Stop
open Rich (Z cap)
open Strand.March (go drive)
variable {f:Coeff} {P:Base} {r:ℝ} {p:Plane}
variable (h:Stop f P r) (he:cap P r=0)
include h he
theorem bright (hp:p∈sky P) (hu:0<(tilt r p).2):vel P.W p≠0:=by
  intro e
  rcases eq_or_ne p.2 0 with hn|hn
  · rcases Rich.axis_zero e hn with rfl|rfl
    · exact sky_clear (h.merit_strict he) hp
    simp [tilt,Z] at hu
  exact (h.shelf he e hn).not_gt (sub_pos.mp hu)
theorem trend (hp:p∈sky P) (hu:0<(tilt r p).2):
    StrictMono (fun t=>(h.point he).energy (tilt r (go P.W p t))):=by
  let j:=fun t=>tilt r (go P.W p t)
  let s:=fun t:ℝ=>(drive P.W p t).2
  have hm:=Strand.March.moving (h.bright he hp hu)
  have hw:∀t,0<s t:=Strand.March.positive _ _
  have hv:Rich.Axis.Move (h.point he) j s:=by
    refine ⟨?_,hm.cont.snd,hw,?_⟩
    · intro t
      let z:=go P.W p
      have hd:HasDerivAt z (s t • vel P.W (z t)) t:=hm.affine_rate (hw t).ne'
      have hx:HasDerivAt (fun t=>(z t).1) (s t*(vel P.W (z t)).1) t:=hd.fst
      have hy:HasDerivAt (fun t=>(z t).2) (s t*(vel P.W (z t)).2) t:=hd.snd
      apply (((hx.const_mul r).add hy).prodMk ((hx.sub (hy.const_mul r)).const_sub 1)).congr_deriv
      rw [show j t=tilt r (z t) from rfl,h.law he];ext <;>simp [Z] <;>ring
    intro t hx
    let w:=vel P.W (go P.W p t)
    have hh:(r*w.1+w.2,-Z r w)=0:=(h.law he _).symm.trans hx
    have h₁:r*w.1+w.2=0:=congrArg Prod.fst hh
    have h₂: -(w.1-r*w.2)=0:=congrArg Prod.snd hh
    have h₃:(1+r^2)*w.1=0:=by linear_combination r*h₁-h₂
    have h₄:w.1=0:=(mul_eq_zero.mp h₃).resolve_left (by positivity)
    have h₅:w.2=0:=by simpa [h₄] using h₁
    exact hm.affine_moving (hw t).ne' (Prod.ext h₄ h₅)
  exact hv.goes (by simpa [j] using hu)
theorem excludes_flat : False:=by
  obtain ⟨p,⟨hp,hh⟩,ht⟩:=h.left
  have hy:0<(tilt r p).2:=by simp [tilt,Z,hh];linarith only [hp]
  let T:=fun p=>(h.point he).energy (tilt r p)
  have hc:Continuous T:=(h.point he).cue.comp (show Continuous (tilt r) by unfold tilt Z;fun_prop)
  have hk:=sky_compact h.high
  obtain ⟨q,hq,hmax⟩:=hk.exists_isMaxOn ⟨p,ht⟩ hc.continuousOn
  obtain ⟨z,hz,hmin⟩:=hk.exists_isMinOn ⟨p,ht⟩ hc.continuousOn
  have hi:T q=0:=by
    rcases (h.outward he hq).eq_or_lt with hv|hv
    · exact (h.point he).axis _ hv.symm
    have hr:=h.trend he hq hv zero_lt_one
    simp only [Strand.March.zero] at hr
    exact (hr.not_ge (hmax (follow hq 1))).elim
  have hj:T z=0:=by
    rcases (h.outward he hz).eq_or_lt with hv|hv
    · exact (h.point he).axis _ hv.symm
    have hr:=h.trend he hz hv (show (-1:ℝ)<0 by norm_num)
    simp only [Strand.March.zero] at hr
    exact (hr.not_ge (hmin (follow hz (-1)))).elim
  have hu:=h.trend he ht hy zero_lt_one
  have hv:T (go P.W p 1)≤T q:=hmax (follow ht 1)
  have hw:T z≤T (go P.W p 0):=hmin (follow ht 0)
  exact hu.not_ge (hv.trans (hi.trans hj.symm ▸ hw))
omit he in
theorem gate:0<cap P r:=h.active.lt_of_ne (fun h₀=>h.excludes_flat h₀.symm)
omit he in
theorem either:P.first=0 ∨ Rich.surplus P r=0:=h.cases.imp_right (fun hb=>hb.resolve_right h.gate.ne')
end Chambers.Sct.Hold.Stop