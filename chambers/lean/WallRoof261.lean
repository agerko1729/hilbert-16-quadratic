import WallSigns261
import WallOpen261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable (p:Params)
def bounty:=1+p.k^2
structure Frame (e L:ℝ) (p:Params):Prop where
  upper:p.N≤L
  edge:e*p.N^2≤p.width^2
  mass:e*p.bounty*p.N^2≤p.M
  distance:e*p.bounty*p.N^4≤p.energy^2
def garden (f:Coeff) (z e L:ℝ):Set Params:={p|Track p ∧ Edge f (p.point z) ∧ Frame e L p}
theorem give:0<p.bounty:=by unfold bounty;positivity
theorem ck:Continuous k:=continuous_fst
theorem cv:Continuous v:=continuous_snd.fst
theorem cb:Continuous b:=continuous_snd.snd
theorem ci:Continuous i:=continuous_const.sub ck
theorem cj:Continuous j:=continuous_const.add cv
theorem cM:Continuous M:=(ci.mul cj).mul (continuous_const.add cb)
theorem cN:Continuous N:=(ci.add cv).add cb
theorem cwidth:Continuous width:=(continuous_const.mul ci).sub cN
theorem cbounty:Continuous bounty:=continuous_const.add (ck.pow 2)
variable {p} {f:Coeff} {z e L:ℝ}
theorem Track.frame_exists (h:Track p) (hp:p.energy≠0):∃e L:ℝ,0<e ∧ 3<L ∧ Frame e L p:=by
  have hm:0<p.M:=mul_pos (mul_pos h.center h.other) (add_pos zero_lt_one h.pos)
  have hw:p.width≠0:=right_ne_zero_of_mul h.rim.trace.ne'
  have step (a b:ℝ) (hb:0<b):∀ᶠ y in 𝓝 (0:ℝ),y*a<b:=by
    have hc:Continuous (fun y:ℝ=>y*a):=by fun_prop
    exact hc.continuousAt.eventually_lt_const (by simpa using hb)
  have ht:∀ᶠ y in 𝓝[>] (0:ℝ),0<y:=self_mem_nhdsWithin
  obtain ⟨x,hx,h₁,h₂,h₃⟩:=(ht.and (((step (p.N^2) _ (sq_pos_of_ne_zero hw)).and
    ((step (p.bounty*p.N^2) _ hm).and (step (p.bounty*p.N^4) _ (sq_pos_of_ne_zero hp)))).filter_mono
      nhdsWithin_le_nhds)).exists
  exact ⟨x,4+p.N,hx,by linarith only [h.rim.high],by linarith,h₁.le,by simpa only [mul_assoc] using h₂.le,
    by simpa only [mul_assoc] using h₃.le⟩
theorem garden_bound (he:3<L):IsCompact (closure (garden f z e L)):=by
  let Q:=Icc (-1:ℝ) (L+1)
  have hj:IsCompact (Q×ˢQ×ˢQ):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply hj.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hj.isClosed
  rintro (q : Params) ⟨h,_,hl⟩
  change q.k∈Q ∧ q.v∈Q ∧ q.b∈Q
  have hu:=hl.upper
  have hc:=h.center
  have hh:=h.other
  have hb:=h.pos
  unfold N i j at *
  have hm: -1<q.k:=by
    rcases h.signs with ⟨hk,_,_⟩|⟨_,hv,_⟩ <;>linarith
  exact ⟨⟨hm.le,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
end Chambers.Sct.Hold.Wall.Params