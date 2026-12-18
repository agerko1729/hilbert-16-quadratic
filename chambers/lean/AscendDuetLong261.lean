import AscendDuetOffset261
import AscendDuetPort261

/-! An elementary curved barrier rules out the entire large
    ordinate range at an occupied weak pair of nonnegative order. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {y S : ℝ} {b : FourCycles.Positive.Profile} (w : LargerSide p)

def offset (p : Params) := unit p*(1+2*p.q)*p.A/4

include w in
theorem offset_pos : 0<offset p := by
  have := (bounds w).2.2.2.2;have := w.pos;have := w.left
  unfold offset;positivity

def lead (p : Params) := p.A/4*(1-2*τ p+(1+2*p.q)*north p)
include w in
theorem offset_cost (hs : railB p (north p)=unit p*(2*(1-p.A)-B p*(1-p.A*S)))
    (ht : res p (north p) 0=unit p*p.A*(B p*S-J p)) :
    cost p (north p) (offset p) y=
      unit p*((2*(1-p.A)-B p*(1-p.A*S)-lead p)*y^2+
      (B p*S-J p-(1-p.A)/4)*p.A*y+(1+2*p.q)/(1+p.q)*p.A^2/4)+p.q*(offset p)^2*y := by
  unfold cost
  rw [res_expand,(north_facts w).1,zero_mul,zero_add,hs,ht]
  have := w.left
  simp only [offset,lead,share,gain,dip,g,off,τ,Params.k]
  field_simp;ring

include w in
theorem cost_pos (hs : railB p (north p)=unit p*(2*(1-p.A)-B p*(1-p.A*S)))
    (ht : res p (north p) 0=unit p*p.A*(B p*S-J p))
    (ha : p.A≤1/3) (hk : (1+p.q)*p.A≤p.k) (hb : B p≤2/3) (hS : 3≤S) (hy : 0<y) :
    0<cost p (north p) (offset p) y := by
  have hq := w.left
  have hp := w.pos
  obtain ⟨hB,_,_,hJ,hU⟩ := bounds w
  have hW := width w
  have hu : p.A*(1+2*p.q)*north p<1 := by
    have he := mul_le_mul_of_nonneg_right hk (mul_pos (show 0<1+2*p.q by positivity) (north_facts w).2.2).le
    have h₁ := hW.2
    unfold τ at h₁
    apply lt_of_mul_lt_mul_left _ (add_pos zero_lt_one hq).le
    linarith only [he,h₁]
  have hi : lead p<1/3 := by
    unfold lead
    linarith only [ha,hu,mul_pos hp hW.1]
  have hv : 3/2<B p*S := by
    linarith only [hB,mul_le_mul_of_nonneg_left hS (show 0≤B p by linarith)]
  have h₁ : 3/4≤2*(1-p.A)-B p*(1-p.A*S)-lead p := by
    linarith only [hb,hi,ha,mul_lt_mul_of_pos_right hv hp]
  have h₂ : -(3/4)≤B p*S-J p-(1-p.A)/4 := by linarith only [hv,hJ,hp]
  have h₃ : 1≤(1+2*p.q)/(1+p.q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [offset_cost w hs ht]
  apply add_pos_of_pos_of_nonneg (mul_pos hU _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg y),
    mul_le_mul_of_nonneg_right h₂ (mul_pos hp hy).le,mul_le_mul_of_nonneg_right h₃ (sq_nonneg p.A),
    sq_nonneg (y-p.A/2),sq_pos_of_pos hp]

theorem long_forbidden (w : Cold p b) (h : Focused p) (hc : Carry p) (hu : 3≤b.S) (hb : B p≤2/3)
    (hk : 1+p.q≤p.k*p.A) (ha : 3≤p.A) : False := by
  have hr := root_radius h w.repr
  let v := p.flipped
  have hA := w.pos
  have hv := w.toLargerSide.mirror
  obtain ⟨h₁,h₂⟩ := horizontal w.toLargerSide w.repr 1
  rw [hr,eq_one w.toLargerSide] at h₁ h₂
  have hs : railB v (north v)=unit v*(2*(1-v.A)-B v*(1-v.A*b.S)) := by
    change railB p.flipped (north p)=unit p*(2*(1-1/p.A)-B p*(1-1/p.A*b.S))
    rw [(dual_rail w.toLargerSide _).2,h₂]
    field_simp;ring
  have ht : res v (north v) 0=unit v*v.A*(B v*b.S-J v) := by
    change res p.flipped (north p) 0=unit p*(1/p.A)*(B p*b.S-J p)
    rw [(dual_rail w.toLargerSide _).1,h₁]
    field_simp
  have hf (y : ℝ) (hy : 0<y) : 0≤cost v (north v) (offset v) y := by
    have hu' : (1+p.q)*(1/p.A)≤p.k := by rw [mul_one_div];exact (div_le_iff₀ hA).mpr hk
    exact (cost_pos hv hs ht (one_div_le_one_div_of_le (show (0:ℝ)<3 by norm_num) ha) hu' hb hu hy).le
  obtain ⟨m,hm,hy⟩ := hc
  obtain ⟨G,hG⟩ := hm
  obtain ⟨T⟩ := FourCycles.Retention.section_exists hG.1.1
  let t := T.return_at hG.1.1
  have he := FourCycles.Confinement.upper_orbit hG.1.1 hG.2.2 hG.2.1 hy
  exact (w.strict he t).not_gt (shifted_excludes hv he hG.2.2 t hy hG.2.1 (fun _ hi=>w.beyond ⟨G,hG⟩ hy hi)
    (north_facts hv).2.1 (offset_pos hv) hf)

end Chambers.Ascend.Duets
