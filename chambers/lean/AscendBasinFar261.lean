/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendBasinSpeed261
import AscendBasinTight261

/-! The gap estimate applies in the indefinite chart as well.
It forces a positive constant term and keeps a passive collision
uniformly away from the lower coefficient cutoff. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Saddle One.Stable
variable {p : Params} {m : Plane} {v r : ℝ}

theorem Area.top_all (h : Area p) (hq : 0<p.q)
    (hx : Cross p m r) (ht : p.field.trace m<0) (hd : deriv (Confinement.delta p.field m) r≤0) :
    p.α < p.A*(p.β-p.θ) := by
  have hp := (h.mode hx ht hd).resolve_right (fun e => hq.not_ge e.2.2.1.le)
  have ha := hp.2.2.1
  have hb := (h.theta.trans h.back).le
  obtain ⟨G,P,r,_,hupp,_,hP,hn⟩ := middle_hits hx hd
  obtain ⟨L,_,d,he⟩ := flights_of_return h.range hupp hP
  let s := d.paired h.range
  have hs : s.e.duration ≤ s.i.duration := by
    rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
    exact hn
  have hg := s.gap_of_short h.range (by linarith [hq]) h.k_pos ha hs
  obtain ⟨l,n,hl,hlA,hAn,hn',hw⟩ := hg
  obtain ⟨hm₀,hfm,hf⟩ := Oblique.Paired.mean_bounds p hp hl hlA hAn hn'
  have ha' := div_pos ha h.pos
  let F := Oblique.Paired.mean p p.f l n
  have hf₀ : 0 < F := pos_of_mul_pos_right
    ((add_pos h.theta (mul_pos ha' hm₀)).trans_le hw) hb
  have hb' : p.θ < (p.β-p.α/p.A)*F := by
    unfold F
    linarith only [hw,mul_lt_mul_of_pos_left hfm ha']
  have hpos := pos_of_mul_pos_left (h.theta.trans hb') hf₀.le
  have hlt : F < 1 := by
    apply lt_of_mul_lt_mul_left (a := p.k) _ h.k_pos.le
    have he := Oblique.Paired.D_limit hp
    have hh := mul_lt_mul_of_pos_left he (sub_pos.mpr (hAn.trans hn'))
    have hk := p.k_gt hp.2.1.2.1
    unfold F
    linarith only [hh,hk,hf,hl,hlA]
  have hv := mul_lt_mul_of_pos_left hlt hpos
  rw [mul_comm p.A,←div_lt_iff₀ h.pos]
  linarith only [hv,hb']

theorem Area.bias_pos (h : Area p) (hq : 0<p.q) (ht : p.α≤p.A*(p.β-p.θ)) : 0<p.j := by
  have he : p.j=(1+p.q)*p.t^2*(p.A^2-p.A+1)-p.A*p.C+p.A*p.β-p.α := by
    rw [p.interpolate_j h.pos h.bank.ne',p.interpolate_e h.pos h.bank.ne']
    have := h.bank.ne'
    unfold Params.t
    field_simp;ring
  have hv : p.C<p.θ := by
    unfold Params.θ
    have hh := h.k_pos
    have hj := h.bank
    exact lt_add_of_pos_right _ (by positivity)
  have hg : 0<p.A^2-p.A+1 := by nlinarith only [sq_nonneg (p.A-1/2)]
  have hk := h.t_pos
  linarith only [he,ht,mul_lt_mul_of_pos_left hv h.pos,
    show 0<(1+p.q)*p.t^2*(p.A^2-p.A+1) by positivity]

theorem Peak.j_limit {E : ℝ} (h : Peak p E) (hq : 0<p.q) : 0≤h.chart.j := by
  apply ge_of_tendsto h.fields.snd_nhds.snd_nhds
  apply Eventually.of_forall
  intro n
  have hw := (h.members n).2.2.1.target_mem
  have ha := (h.members n).2.2.2.1
  have hd := (slopes (h.nests n) hw (h.sink n)).2.1.le
  exact (ha.bias_pos hq (ha.top_all hq (h.nests n).mid (h.sink n) hd).le).le

def cutoff (p : Params) := -|p.C|-p.A^2*p.t/(p.q*p.t)^2-1

theorem Area.crash_far (h : Area p) (g : Crash p v) (hj : 0≤p.j) :
    cutoff p<p.e := by
  have hv := g.low
  have hk := h.t_pos
  have ha := h.pos
  have hq := g.positive
  have hm := g.vanish
  unfold well Confinement.c₁ Confinement.c₂ at hm
  have hs := sub_neg.mp (h.slant g.low g.high)
  have hy : p.q*p.A^2*p.t^2+v^3*(p.C*v-p.e)≤p.A^2*p.t*v := by
    linarith only [hm,mul_nonneg hj (sq_nonneg v),
      mul_nonneg (show 0≤p.A*p.t*v by positivity) (sub_nonneg.mpr g.high.le)]
  have hw : p.q*p.t≤v := by
    apply le_of_mul_le_mul_left (a:=p.A^2*p.t) _ (by positivity)
    linarith only [hy,mul_nonneg (pow_pos hv 3).le (sub_nonneg.mpr hs.le)]
  have hr : v^2*(p.C*v-p.e)≤p.A^2*p.t := by
    apply le_of_mul_le_mul_left (a:=v) _ hv
    linarith only [hy,show 0≤p.q*p.A^2*p.t^2 by positivity]
  have hu : p.C*v-p.e≤p.A^2*p.t/(p.q*p.t)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2)
      (sub_nonneg.mpr hs.le)).trans hr
  unfold cutoff
  linarith only [hu,mul_le_mul_of_nonneg_right (neg_abs_le p.C) hv.le,
    mul_le_mul_of_nonneg_left g.high.le (abs_nonneg p.C)]

theorem Peak.crash_far {E : ℝ} (h : Peak p E) (g : Crash h.chart v) (he : E≤cutoff p) :
    E<h.u.2.1 := by
  have hi : cutoff p≤cutoff h.chart := by
    change -|p.C|-p.A^2*p.t/(p.q*p.t)^2-1≤-|p.C|-h.u.1^2*p.t/(p.q*p.t)^2-1
    have ht : 0≤p.t := h.range.t_pos.le
    have ha : 0≤h.u.1 := h.range.pos.le
    gcongr
    exact h.initial
  exact (he.trans hi).trans_lt (h.range.crash_far g (h.j_limit g.positive))

end Chambers.Ascend.Basin
