import AscendEachRelay261

/-! Possible exits on each side are interior zeros, vanishing
    heat, neutral physical returns, and mixed arcs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {m : Plane} {G : Orbit}

def Danger (p : Params) := ∃m r, p.A<m.2 ∧ Cross p m r ∧ deriv (D p m) r=0

structure Good (p : Params) : Prop where
  top : 0<p.R p.A
  floor : Short p
  safe : ¬Danger p
  dry : ¬Nonempty (Flight p)

theorem Close.slope (h : Close x p) {y : ℝ} (hy : p.A≤y) (he : p.R y=0) : slope p y<0 := by
  let w := h.side
  rcases le_total (1-p.q) (p.A*(1+p.q)) with hc|hc
  · have ht := curved h.plank.choose_spec.toRepresents w.theta.le (w.pos.trans_le hy).ne'
      (curve_right w.pos w.left w.right hc hy)
    rw [he] at ht
    exact neg_of_mul_neg_right ht (w.pos.le.trans hy)
  rcases hy.eq_or_lt with rfl|hy
  · exact w.weak hc he (fun _ h₁=>h.below h₁)
  exact w.positive hc hy he h.top

theorem upper (h : Close x p) (hs : Short p) (he : p.field.eval m=0) (hy : 0<m.2) :
    p.A≤m.2 ∧ 0<det (model p) m := by
  obtain ⟨_,_,hr,hd,_⟩ := axis_zero h.side he
  have hh : p.A≤m.2 := le_of_not_gt (fun hu=>(hs _ ⟨hy,hu⟩).ne' hr)
  rw [←determinant,hd]
  exact ⟨hh,mul_pos_of_neg_of_neg (neg_neg_of_pos hy) (h.slope hh hr)⟩

theorem lower (h : Close x p) (hs : Short p.flipped) (he : p.field.eval m=0) (hy : m.2<0) :
    0<det (model p) m := by
  have ha := h.side.pos
  let u := p.flipConjugacy ha.ne'
  have hh := upper h.flip hs (u.equilibrium he) (div_pos (neg_pos.mpr hy) ha)
  have hd : det (model p.flipped) (u.map m)=det (model p) m/p.A^2 := by
    change det (model p.flipped) (p.flipPoint m)=_
    simp [det,model,Params.flipped,Params.flipPoint]
    field_simp [ha.ne'];ring
  rw [hd] at hh
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos ha)).mp hh.2

theorem Close.pure (h : Close x p) (hu : Short p) (hv : Short p.flipped) : Pure (model p) := by
  intro m hm
  rw [←evalu] at hm
  rcases lt_or_gt_of_ne (axis_zero h.side hm).1 with hy|hy
  · exact lower h hv hm hy
  exact (upper h hu hm hy).2

theorem Good.hot (h : Good p) (w : Close x p) (he : p.field.eval m=0) (hy : 0<m.2) :
    p.A<m.2 ∧ 0<p.field.trace m := by
  have ha : p.A<m.2 := (upper w h.floor he hy).1.lt_of_ne (fun e=>h.top.ne' (e.symm ▸ (axis_zero w.side he).2.2.1))
  rw [Params.mark_trace w.side.hp hy he,Params.h]
  exact ⟨ha,div_pos (mul_pos (sub_pos.mpr ha) (by linarith only [hy])) hy⟩

theorem Good.front (h : Good p) (w : Close x p) (he : p.field.eval m=0) (hy : 0<m.2)
    (hg : p.field.PeriodicOrbit G) (hs : Surrounds G m) : p.field.hyperbolic G := by
  obtain ⟨u,_,hu,hr⟩ := launches hg hs
  have hh := disk_return hg hs he (horiz p) hu (hr true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hg hs he (horiz p) hu (hr true)
  have hne : deriv (D p m) (u true)≠0 := fun hn=>h.safe ⟨_,_,(h.hot w he hy).1,⟨he,hy,hh,hv⟩,hn⟩
  rw [D,delta_eq hh he,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hh.orbit he hv
  have hmem : launch m (u true)∈Γ∩markRay m := hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (hr true) hmem.1]
  exact ⟨_,_,hP,hne⟩

theorem back (h : Good p.flipped) (w : Close x p) (he : p.field.eval m=0) (hy : m.2<0)
    (hg : p.field.PeriodicOrbit G) (hs : Surrounds G m) : p.field.hyperbolic G := by
  have ha := w.side.pos
  let u := p.flipConjugacy ha.ne'
  have hu : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 p.flipPoint; unfold Params.flipPoint;fun_prop
  have hpos : 0<(u.map m).2 := div_pos (neg_pos.mpr hy) ha
  obtain ⟨_,_,hk,hq⟩ := h.front w.flip (u.equilibrium he) hpos (u.periodic hg) (Conjugacy.surrounds_map u.map hs)
  obtain ⟨s⟩ := Retention.section_exists hg
  let t := s.return_at hg
  obtain ⟨Q,hQ,hm⟩ := u.returnAt t hu
  rw [hk.deriv_eq hQ] at hq
  refine ⟨_,_,t,?_⟩
  intro h₁
  rcases hm with ⟨_,rfl⟩|⟨_,he⟩
  · exact hq h₁
  rw [h₁,one_mul] at he
  exact hq he

theorem Close.valid (h : Close x p) (hu : Good p) (hv : Good p.flipped) : model p∈U := by
  have hw := h.pure hu.floor hv.floor
  apply (regular_iff _).mpr
  rintro (he|he|he|he)
  · obtain ⟨m,hm,hd|⟨_,ht⟩⟩ := he
    · exact (hw _ hm).ne' hd
    rw [←trace] at ht
    rw [←evalu] at hm
    rcases lt_or_gt_of_ne (axis_zero h.side hm).1 with hy|hy
    · let u := p.flipConjugacy h.side.pos.ne'
      have hh := (hv.hot h.flip (u.equilibrium hm) (div_pos (neg_pos.mpr hy) h.side.pos)).2
      rw [Tests.flip_trace h.side.pos,ht,mul_zero] at hh
      exact hh.false
    exact (hu.hot h hm hy).2.ne' ht
  · exact h.side.infinity he
  · apply Capture.nonneutral_of_hyperbolic _ he
    simp only [model_field]
    intro G hp
    have hz : ∃ z, p.field.eval z=0 ∧ Surrounds G z := by
      obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
      exact (show Loop p.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
    obtain ⟨z,hz,hs⟩ := hz
    rcases lt_or_gt_of_ne (axis_zero h.side hz).1 with hy|hy
    · exact back hv h hz hy hp hs
    exact hu.front h hz hy hp hs
  exact (h.side.circuit_emits hw he).elim hu.dry hv.dry

end Chambers.Ascend.Duets.OneEach