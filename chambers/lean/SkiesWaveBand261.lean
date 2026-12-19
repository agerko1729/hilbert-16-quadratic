import SkiesWaveDirection261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel Lift
open Jet.Patch (line)
variable {p C e l s t d D h R ρ:ℝ} {x y:Box} {q:Plane} {K:Set Plane} {j:Coeff}
def rect (u v R:ℝ):Set Plane:=Icc u v ×ˢ Icc (-R) R
def mask (d R ρ:ℝ):Set Plane:=rect (-1) d (2*R+2) ∩ {q|ρ/2≤‖q‖}
def undo (C:ℝ) (q:Plane):=flipY (xy C q.1 q.2)
theorem mask_c (d R ρ:ℝ):IsCompact (mask d R ρ):=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const continuous_norm)
theorem ragged (hρ:0<ρ) (hd:d<b x) (hq:q∈mask d R ρ): -1≤q.1 ∧ q.1<b x ∧ q≠0:=by
  exact ⟨hq.1.1.1,hq.1.1.2.trans_lt hd,norm_pos_iff.mp ((half_pos hρ).trans_le hq.2)⟩
theorem undo_rad (hc:0<C) (hz:0<1+C*(flipY q).2):undo C (rad C q)=q:=by
  change flipY (xy C (Z C (flipY q)) (speed C (flipY q)))=_
  rw [decode hc hz,flipY_twice]
theorem rad_undo (hc:0<C) (hz:0<1+q.1):rad C (undo C q)=q:=by
  unfold rad undo;rw [comp_apply,flipY_twice,ZU,encodeZ hc hz,encodeU hc hz]
theorem place_eq (hc:0<C) (hz:0<1+top p x (rad C q).1 l):ZU C (out p C x e l q)=warp p x e l (rad C q):=by
  change ZU C (xy C (top p x (rad C q).1 l) (run p x e (rad C q).1 (rad C q).2 l))=_
  rw [ZU,encodeZ hc hz,encodeU hc hz];rfl
structure Canvas (C D R ρ:ℝ) (j:Coeff) (K:Set Plane):Prop where
  guard:Guard j K
  moving:∀q∈rim K,vel j q≠0
  right:∀q∈closure (inner K),0<1+C*q.2 ∧ Z C q≤D ∧ |speed C q|≤R
  away:∀q∈rim K,ρ≤‖ZU C q‖
structure Band (p:ℝ) (x:Box) (e l D d R ρ:ℝ):Prop extends Span p x l d where
  clamp:∀z∈Icc (-1) d,scale p x z l≤2 ∧ 1/2≤coef p x z l ∧ |run p x e z 0 l|≤1 ∧ z-top p x z l≤(d-D)/2
  close:∀q∈rect (-1) d (2*R+2),‖warp p x e l q‖<‖q‖+ρ/2
theorem bind (hx:Base p x) (hd:d<b x) (hD:D<d) (hρ:0<ρ) (e R:ℝ):
    ∀ᶠl in 𝓝 (0:ℝ),Band p x e l D d R ρ:=by
  have ha:∀ᶠl in 𝓝 (0:ℝ),∀z∈Icc (-1) d,0<scale p x z l ∧ scale p x z l≤2 ∧
      1/2≤coef p x z l ∧ |run p x e z 0 l|≤1 ∧ z-top p x z l≤(d-D)/2:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z hz
    have hv:ContinuousAt (φ p x) z:=(Dφ (degree hx hz.1 (hz.2.trans_lt hd)).ne').continuousAt
    have h₁:ContinuousAt (fun a:Plane=>scale p x a.2 a.1) (0,z):=by unfold scale;fun_prop
    have h₂:ContinuousAt (fun a:Plane=>coef p x a.2 a.1) (0,z):=by unfold coef χ;fun_prop
    have h₃:ContinuousAt (fun a:Plane=>|run p x e a.2 0 a.1|) (0,z):=by unfold run ψ χ Wave.d;fun_prop
    have h₄:ContinuousAt (fun a:Plane=>a.2-top p x a.2 a.1) (0,z):=by unfold top;fun_prop
    filter_upwards [h₁.eventually_const_lt (show 0<scale p x z 0 by simp [scale]),
      h₁.eventually_lt_const (show scale p x z 0<2 by simp [scale]),
      h₂.eventually_const_lt (show 1/2<coef p x z 0 by norm_num [coef]),
      h₃.eventually_lt_const (show |run p x e z 0 0|<1 by simp [run]),
      h₄.eventually_lt_const (show z-top p x z 0<(d-D)/2 by simpa [top] using half_pos (sub_pos.mpr hD))] with a h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂.le,h₃.le,h₄.le,h₅.le⟩
  have hb:∀ᶠl in 𝓝 (0:ℝ),∀q∈rect (-1) d (2*R+2),‖warp p x e l q‖<‖q‖+ρ/2:=by
    apply (show IsCompact (rect (-1) d (2*R+2)) from isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro q hq
    have hv:ContinuousAt (φ p x) q.1:=(Dφ (degree hx hq.1.1 (hq.1.2.trans_lt hd)).ne').continuousAt
    have hw:ContinuousAt (fun a:ℝ×Plane=>‖warp p x e a.1 a.2‖) (0,q):=by unfold warp top run ψ χ Wave.d;fun_prop
    exact hw.eventually_lt (continuousAt_snd.norm.add continuousAt_const) (by simpa [warp,top,run] using half_pos hρ)
  filter_upwards [ha,hb] with l ha hb
  exact ⟨⟨hx,hd.le,fun z hz=>(ha z hz).1⟩,fun z hz=>(ha z hz).2,hb⟩
end Chambers.Skies.Median.Coast.Wave