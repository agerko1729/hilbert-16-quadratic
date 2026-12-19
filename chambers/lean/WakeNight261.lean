import WakeAdjust261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (valueS)
variable {d:Site} {r:ℝ}
def Night (f:Coeff) (v:Site):=Shore v ∧ See f v ∧ negative v
def fence (v:Site):=1+2*v.1.1≤(1-2*v.1.1)*v.2.1
theorem Night.fence (h:Night f v):Wake.fence v:=by
  obtain ⟨a,ha,hs,hv⟩:=Form.sheet h.1
  have hh:Fade.score (decode v)<0:=h.2.2
  rw [←hv] at hh
  have hu:a.sign≤0:=le_of_not_gt (mt (Gauge.positive ha (Gauge.back ha hs)).mpr hh.not_gt)
  change 1+2*(decode v).q≤(1-2*(decode v).q)*(decode v).A
  rw [←hv];exact (Gauge.narrow ha hu).2.le
theorem Night.look (h:Night f v):glimpse negative f v:=
  h.2.1.glimpse ((Keel.smooth_score h.1.high).continuousAt.eventually_lt_const h.2.2)
def below (r:ℝ) (u v:Site):=v.1.1=u.1.1 ∧ v.1.2≤u.1.2 ∧ r*v.2.1≤v.1.2 ∧ v.2.1≤u.2.1
theorem below.trans {g:Site} (h:below r u v) (k:below r v g):below r u g:=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.1,k.2.2.2.trans h.2.2.2⟩
theorem fits.shift (hd:fits d r) (hr:0<r) (ht:0<x) (hv:r*v.2.1≤v.1.2):
    below r v (paddle d (v,x)) ∧ (paddle d (v,x)).2.1<v.2.1:=by
  have ha:(paddle d (v,x)).2.1<v.2.1:=by rw [step₂];exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht (hd.west hr))
  have he:(paddle d (v,x)).1.2=v.1.2+x*d.1.2:=by rw [step₁];rfl
  refine ⟨⟨?_,?_,?_,ha.le⟩,ha⟩
  · rw [step₁];simp [hd.1]
  · rw [he];exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hd.2.1)
  rw [step₂,he];dsimp only;linarith only [hv,mul_lt_mul_of_pos_left hd.2.2 ht]
theorem fence.fits (h:fence v) (hh:Water v) (hr:0<r):Wake.fits (left v) r:=by
  have ha:0<v.2.1:=hh.high.mode.1
  have hq:0<v.1.1:=hh.high.mode.2.2.1
  have hv:(left v).2.1<0:=by
    change 2/(1+v.2.1)-(1-v.1.1)<0
    rw [sub_neg,div_lt_iff₀ (by positivity)]
    unfold fence at h
    linarith only [h,mul_pos ha hq,hq]
  exact ⟨rfl,le_rfl,mul_neg_of_pos_of_neg hr hv⟩
structure Dark (f:Coeff) (v:Site):Prop where
  water:Water v
  see:glimpse negative f v
  score:valueS v≤0
  narrow:fence v
theorem gloom (hh:Night f u) (hr:0<r)
    (he:∃ᶠ z in 𝓝 v,below r u z ∧ Night f z):below r u v ∧ Dark f v:=by
  have hp:v.1.1=u.1.1:=by
    by_contra hn
    obtain ⟨_,hs,hv⟩:=(he.and_eventually (continuousAt_fst.fst.eventually_ne hn)).exists
    exact hv hs.1.1
  have hs:below r u v:=⟨hp,
    carry (he.mono fun _ h=>h.1.2.1) continuousAt_fst.snd continuousAt_const,
    carry (he.mono fun _ h=>h.1.2.2.1) (continuousAt_const.mul continuousAt_snd.fst) continuousAt_fst.snd,
    carry (he.mono fun _ h=>h.1.2.2.2) continuousAt_snd.fst continuousAt_const⟩
  have hg:=he.mono fun _ h=>h.2
  have hq:0<v.1.1:=by rw [hp];exact hh.1.high.mode.2.2.1
  have hi:v.1.1<1/3:=by rw [hp];exact hh.1.high.bound.1.2.1
  have hn:fence v:=carry (H:=fun z=>1+2*z.1.1) (G:=fun z=>(1-2*z.1.1)*z.2.1) (hg.mono fun _ h=>h.fence) (by fun_prop) (by fun_prop)
  have ha:0<v.2.1:=pos_of_mul_pos_right ((show 0<1+2*v.1.1 by positivity).trans_le hn) (by linarith only [hi])
  have hc:0<v.1.2:=(mul_pos hr ha).trans_le hs.2.2.1
  have hu:1+2*v.1.1<v.2.1:=by unfold fence at hn;linarith only [hn,mul_pos hq ha]
  have hw:=converge (hg.mono fun _ h=>⟨h.1.toWater,broad_dark h.1.toWater h.2.2.le⟩) hq hi hc hu
  have hs':valueS v≤0:=carry (hg.mono fun _ h=>h.2.2.le) (Keel.smooth_score hw.high).continuousAt continuousAt_const
  exact ⟨hs,hw,glimpse_limit (hg.mono fun _ h=>h.look),hs',hn⟩
end Chambers.Sct.Jump.Shoal.Wake
