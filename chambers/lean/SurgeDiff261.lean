import SurgeDeriv261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
def proj (q C:ℝ) (u:Arc):= -(J q C u)^2*lift q+C+Y q C u*size q C u+Z q C u*size q C u^2
def tax (q C:ℝ) (u:Arc):=(proj q C u+J q C u*fund q*(J q C u-1))*(J q C u-1)^3
theorem invoice (ha: -(1/2)<q) (hc:Clear q C u):budget q (move q C u)=tax q C u:=by
  unfold budget move data a
  change ((placed q C u).U+J q C u*fund q)*(J q C u-1)^4=_
  rw [DoubleParams.U,initial (p:=placed q C u) ha]
  change (proj q C u/(J q C u-1)+J q C u*fund q)*(J q C u-1)^4=_
  have hn:=sub_pos.mpr hc.long
  unfold tax
  field_simp
theorem size_rate (h:Area q C r):at₀ r (size q C) (s' q C r):=by
  obtain ⟨hc,hs,_⟩:=start (C:=C) h.T h.zone
  have hu:HasDerivAt (step r) (0,1) 0:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0)
  have hv:at₀ r (size q C) (deriv (size q C ∘ step r) 0):=
    ((hc.csize.differentiableAt (by decide)).comp 0 hu.differentiableAt).hasDerivAt
  obtain ⟨ha,_,_,hb⟩:=derivatives q C r
  have he: (fun t=>X q C (r,t)*size q C (r,t)-1)=ᶠ[𝓝 0]
      (fun t=>H q C (r,t)*size q C (r,t)^2):=
    (hu.continuousAt.eventually hc.stable).mono fun _ hw=>hw.equal
  have hi:=(((ha.mul hv).sub_const 1).congr_of_eventuallyEq he.symm).unique (hb.mul (hv.pow 2))
  apply hv.congr_deriv
  apply (eq_div_iff (sub_pos.mpr h.zone).ne').mpr
  simp [step,hs,startH h.T] at hi
  linarith only [hi]
def bill (q C:ℝ) (r:Slice):=(3*a r+(5*K r-1)*fund q-2*K r*lift q)*k' q C r+
    dy' q C r+dz' q C r+(e q C r+2*j q C r)*s' q C r
theorem cash (h:Area q C r):at₀ r (tax q C) ((K r-1)^3*bill q C r):=by
  obtain ⟨ha,hb,hc,_⟩:=derivatives q C r
  have hd:=size_rate h
  have he:at₀ r (J q C) (k' q C r):=((ha.mul hd).sub_const 1).congr_deriv
    (by simp [k',step,(start (C:=C) h.T h.zone).2.1])
  have hp:=(((((he.pow 2).neg.mul_const (lift q)).add_const C).add (hb.mul hd)).add (hc.mul (hd.pow 2)))
  have hk:=he.sub_const 1
  refine ((hp.add ((he.mul_const (fund q)).mul hk)).mul (hk.pow 3)).congr_deriv ?_
  simp [bill,step,J,(start (C:=C) h.T h.zone).2.1]
  unfold e j;ring
end Sweep
end Chambers.Rock.Surge