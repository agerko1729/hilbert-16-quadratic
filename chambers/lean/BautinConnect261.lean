import BautinWest261
import BautinNorth261

/-! Every recurrent network pivoted above the horizontal divider
forces an interior connection from west to the northern saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p : Params} {N : Network (model p)} {a b : Space} {z : ℝ → Space}

def Y (v : Space) := v.1.2
def rate (p : Params) (v : Space) := v.1.1-radial (model p) v
def east : Space := ((1,0),0)

theorem yaxis (v : Space) (hv : v∈disk) (hw : v.2=0) (hy : Y v=0) : v=west ∨ v=east := by
  rcases v with ⟨⟨x,y⟩,w⟩
  change y=0 at hy
  change w=0 at hw
  subst y;subst w
  rcases mul_eq_zero.mp (show (x+1)*(x-1)=0 by linarith only [hv.1]) with h|h
  · left;rw [show x= -1 by linarith];rfl
  right;rw [show x=1 by linarith];rfl

theorem on_eq (e : Trajectory (model p) z) {t : ℝ} (hw : (z t).2=0) : Y (z t)≠0 := by
  intro hy
  rcases yaxis _ (e.mem t) hw hy with he|he <;>
    apply e.moving t <;> simp [he,west,east,compact,hom,radial,model]

theorem y_rate (e : Trajectory (model p) z) (t : ℝ) :
    HasDerivAt (Y ∘ z) (rate p (z t)*Y (z t)+g p*(z t).2^2) t :=
  (e.Y t).congr_deriv (by simp [compact,hom,model,rate,Y,g];ring)

structure Upper (p : Params) : Prop where
  positive : 0<p.q
  upper : p.q<1
  force : 0<g p
  endneg : p.C<0
  clean : ∀ v, saddle (model p) v → 0≤Y v → v.2=0

namespace Upper
variable (h : Upper p)
include h

theorem keep (e : Trajectory (model p) z) {s t : ℝ} (hst : s<t) (hs : 0≤Y (z s)) : 0<Y (z t) := by
  apply FourCycles.Excursion.upcross hst (fun x _ => (y_rate e x).differentiableAt) _ hs
  intro x _ hx
  change Y (z x)=0 at hx
  rw [(y_rate e x).deriv,hx,mul_zero,zero_add]
  exact mul_pos h.force (sq_pos_of_ne_zero fun he => on_eq e he hx)

theorem arrival (e : N.Track a b z) (hs : ∃ t, 0<Y (z t)) : b=west ∨ North p b := by
  obtain ⟨s,hs⟩ := hs
  have hp : ∀ᶠ t in atTop, 0<Y (z t) := (eventually_gt_atTop s).mono fun _ ht => h.keep e.orbit ht hs.le
  have hy : Tendsto (Y ∘ z) atTop (𝓝 (Y b)) := continuous_fst.snd.continuousAt.tendsto.comp e.stop
  have hb := ge_of_tendsto hy (hp.mono fun _ hh => hh.le)
  have hw := h.clean b (N.isSaddle e.right) hb
  rcases eq_or_lt_of_le hb with hb|hb
  swap
  · exact .inr ⟨hw,hb,N.isSaddle e.right⟩
  rcases yaxis b (N.isSaddle e.right).1 hw hb.symm with he|he
  · exact .inl he
  have hm : 0<rate p b := by simp [he,rate,east,radial,hom,model];linarith [h.upper]
  have hc : Continuous (rate p) := by unfold rate radial hom;fun_prop
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hp.and ((hc.continuousAt.tendsto.comp e.stop).eventually (lt_mem_nhds hm)))
  have hu : StrictMonoOn (Y ∘ z) (Ici t) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) e.orbit.cont.fst.snd.continuousOn
    intro x hx
    obtain ⟨hx,hr⟩ := ht x (show x∈Ici t from interior_subset hx)
    change 0<deriv (Y ∘ z) x
    rw [(y_rate e.orbit x).deriv]
    exact add_pos_of_pos_of_nonneg (mul_pos hr hx) (mul_nonneg h.force.le (sq_nonneg _))
  have hh := ge_of_tendsto hy ((eventually_gt_atTop t).mono fun x hx =>
    (hu (show t≤t from le_rfl) hx.le hx).le)
  exact ((ht _ le_rfl).1.not_ge (hh.trans_eq hb.symm)).elim

theorem west_of_north (ha : a∈N.knots) (hn : North p a) : west∈N.knots := by
  obtain ⟨b,z,e⟩ := N.leaves ha
  have hu : 0<p.k := sub_pos.mpr h.upper
  have hr := (hn.shape hu h.endneg).2.2.2
  have he : ∀ t, (z t).2=0 := by
    rcases N.height.dichotomy e with he|he
    · exact he
    have hi := continuous_snd.continuousAt.tendsto.comp e.start
    rw [hn.pole] at hi
    exact ((neg_neg_of_pos hr).not_ge (Barrier.goes_left (N.height.ode _ _ _ e) hi
      ((N.height.rate _ ha).tendsto.comp e.start) he)).elim
  have hs : ∃ t, 0<Y (z t) := ((continuous_fst.snd.continuousAt.tendsto.comp e.start).eventually
    (lt_mem_nhds hn.upper)).exists
  rcases h.arrival e hs with rfl|hp
  · exact e.right
  have hv := hn.unique hp hu h.endneg
  subst b
  exact (Equator.cannot_return e.toArc he).elim

theorem west_knot {v : Plane} (hv : 0≤v.2) (hr : N.Pivot v) : west∈N.knots := by
  obtain ⟨a,ha,t,ht,hh⟩ := hr.ray (v:=(0,1)) (by simp)
  have he := congrArg Prod.snd hh
  change a.1.2-a.2*v.2=t*1 at he
  have hy : 0<Y a := by unfold Y;linarith only [he,ht,mul_nonneg (Network.disk_mem ha).2 hv]
  rcases ha with ha|⟨u,w,z,e,s,rfl⟩
  · exact h.west_of_north ha ⟨h.clean _ (N.isSaddle ha) hy.le,hy,N.isSaddle ha⟩
  rcases h.arrival e ⟨s,hy⟩ with rfl|he
  · exact e.right
  exact h.west_of_north e.right he

theorem connect (ha : west∈N.knots) :
    ∃ b z, North p b ∧ N.Track west b z ∧ ∀ t, 0<(z t).2 ∧ 0<Y (z t) := by
  obtain ⟨b,z,e⟩ := N.leaves ha
  have hw : ∀ t, 0<(z t).2 := by
    rcases N.height.dichotomy e with he|he
    · have hc : Continuous (rate p) := by unfold rate radial hom;fun_prop
      have hd (t : ℝ) : HasDerivAt (Y ∘ z) (rate p (z t)*Y (z t)) t := by simpa [he t] using y_rate e.orbit t
      have hh := Barrier.goes_left hd (continuous_fst.snd.continuousAt.tendsto.comp e.start)
        (hc.continuousAt.tendsto.comp e.start) (fun t => on_eq e.orbit (he t))
      simp [rate,west,hom,model,radial] at hh
      linarith [h.upper]
    exact fun t => (e.orbit.mem t).2.lt_of_ne' (he t)
  have hy (t : ℝ) : 0<Y (z t) := by
    have hd := test_level e.orbit e.start hw h.upper (a:= -1) (b:=0) (by simpa using h.force)
    have hx := (continuous_fst.fst.continuousAt.tendsto.comp e.start).eventually (gt_mem_nhds
      (show west.1.1<0 by norm_num [west]))
    obtain ⟨s,hs,hh,hk⟩ := ((eventually_lt_atBot t).and (hd.and hx)).exists
    refine h.keep e.orbit hs (le_of_lt ?_)
    apply (mul_pos_iff_of_pos_left (neg_pos.mpr hk)).mp
    simpa [level,Y] using hh
  rcases h.arrival e ⟨0,hy 0⟩ with rfl|hb
  · have hr := Network.pole_radial e rfl rfl hw
    exact (hr.1.not_gt hr.2).elim
  exact ⟨b,z,hb,e,fun t => ⟨hw t,hy t⟩⟩
end Upper
end Chambers.Bautin.Sky
