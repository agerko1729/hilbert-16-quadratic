import BautinContrary261
import BautinEnds261

/-! Near the two forced ends, a finite pair of equal-height
points contradicts the energy order. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open FourCycles.Saddle (W height)
variable {p : Params} (u : Flight p)

theorem larger {L M : Filter ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f L (𝓝 a)) (hg : Tendsto g M (𝓝 b)) (hh : a<b) :
    ∃ r : ℝ, (∀ᶠ s in L, f s<r) ∧ ∀ᶠ t in M, r<g t := by
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  exact ⟨r,hf.eventually (gt_mem_nhds hr),hg.eventually (lt_mem_nhds hr')⟩

theorem Flight.equal_pair (h : p.saddleRange) {L R : ℝ → Prop}
    (hL : ∀ᶠ s in atBot, L s) (hR : ∀ᶠ t in atTop, R t) :
    ∃ s t, L s ∧ R t ∧ u.y s<p.A ∧ p.A<u.y t ∧ 0<u.base s ∧ u.base s=u.base t := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hR.and (u.top.eventually (eventually_gt_atTop p.A)))
  obtain ⟨s,hs,ha,hb⟩ := (hL.and ((u.bottom.eventually (gt_mem_nhds h.1)).and
    ((u.from_west h).1.eventually (eventually_gt_atTop (max 0 (u.base r)))))).exists
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop r).and
    (u.toward_north.1.eventually (eventually_gt_atTop (u.base s)))).exists
  have hc : Continuous u.base := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp := u.pos x
    have hq := u.good.positive
    have hk : 0<p.k := sub_pos.mpr u.good.upper
    have hy := (u.dy x).continuousAt
    have he := (FourCycles.Saddle.S_deriv p hp).continuousAt.comp hy
    unfold base FourCycles.Saddle.F FourCycles.Saddle.K
    fun_prop (disch := positivity)
  obtain ⟨a,ha',he⟩ := intermediate_value_Icc ht.le hc.continuousOn
    ⟨(lt_of_le_of_lt (le_max_right _ _) hb).le,ht'.le⟩
  exact ⟨s,a,hs,(hr _ ha'.1).1,ha,(hr _ ha'.1).2,(le_max_left _ _).trans_lt hb,he.symm⟩

theorem Flight.same (h : p.saddleRange) (ht : p.θ≠0) :
    ∃ s t, u.y s<p.A ∧ p.A<u.y t ∧ 0<u.base s ∧ u.base s=u.base t ∧
    0<(u.pressure t-u.pressure s)*(u.pace t-u.pace s) := by
  obtain ⟨_,ha,hb⟩ := u.from_west h
  obtain ⟨_,hc,hd⟩ := u.toward_north
  rcases mul_pos_iff.mp (u.compare ht) with he|he
  · obtain ⟨_,hl,hr⟩ := larger ha hc (sub_pos.mp he.1)
    obtain ⟨_,h₁,h₂⟩ := larger hb hd (sub_pos.mp he.2)
    obtain ⟨s,t,hs,ht,hu,hv,hp,hm⟩ := u.equal_pair h (hl.and h₁) (hr.and h₂)
    exact ⟨s,t,hu,hv,hp,hm,mul_pos (sub_pos.mpr (hs.1.trans ht.1)) (sub_pos.mpr (hs.2.trans ht.2))⟩
  obtain ⟨_,hr,hl⟩ := larger hc ha (sub_neg.mp he.1)
  obtain ⟨_,h₂,h₁⟩ := larger hd hb (sub_neg.mp he.2)
  obtain ⟨s,t,hs,ht,hu,hv,hp,hm⟩ := u.equal_pair h (hl.and h₁) (hr.and h₂)
  exact ⟨s,t,hu,hv,hp,hm,mul_pos_of_neg_of_neg
    (sub_neg.mpr (ht.1.trans hs.1)) (sub_neg.mpr (ht.2.trans hs.2))⟩

include u in
theorem Flight.impossible (h : p.saddleRange) (ht : p.θ≠0) (hm : Mismatch p) : False := by
  obtain ⟨s,t,hs,ht,hg,he,hv⟩ := u.same h ht
  have hh : height p (u.y s)=height p (u.y t) := by
    rw [FourCycles.Saddle.height_eq p (by linarith [u.good.positive])]
    change -FourCycles.Saddle.F p (u.y s)= -FourCycles.Saddle.F p (u.y t) at he
    dsimp;linarith
  have hd := u.contrary h hm (u.pos s) hs ht hh
  unfold pressure pace at hv
  rw [←he,←sub_div,←sub_div,div_mul_div_comm] at hv
  exact hd.not_gt ((div_pos_iff_of_pos_right (mul_pos hg hg)).mp hv)

theorem Upper.no_pivot (hf : Upper p) (h : p.saddleRange) (ht : p.θ≠0)
    (hm : Mismatch p) (N : Network (model p)) {v : Plane} (hv : 0≤v.2) : ¬N.Pivot v := by
  intro he
  obtain ⟨b,z,hb,e,hz⟩ := hf.connect (hf.west_knot hv he)
  let u : Flight p := ⟨hf,b,hb,z,e.toArc,fun t => (hz t).1,fun t => (hz t).2⟩
  exact u.impossible h ht hm
end Chambers.Bautin.Sky
