import AscendRoofEnd261
import AscendRoofTurn261

/-! A nonstationary motion in a lower comparison
region makes arbitrarily late excursions to both sides
of the source ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Roof)
variable {p : Params} {m : Plane} {z : ℝ → Space}

theorem Well.spring (h : Well p m) (ht : 0<p.field.trace m) :
    vel (model p) m=0 ∧ 0<det (model p) m ∧ 0<tr (model p) m :=
  ⟨(evalu _ _).symm.trans h.zero,(determinant _ _).symm.trans_gt h.positive,(trace _ _).symm.trans_gt ht⟩

theorem Well.heights (h : Well p m) (ht : 0<p.field.trace m) (u : Roof p)
    (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (hs : ∀ᶠ t in atTop, z t∈u.inside) :
    ∃ v∈Limit.omega z, ∃ w∈Limit.omega z, 0<v.2 ∧ 0<w.2 ∧ (affine v).2<(affine w).2 := by
  obtain ⟨v,hv,hW⟩ := u.finite_point hf hz hs
  have hh := Wheel.omega_sub isClosed_closure (hs.mono (fun _ h => subset_closure h))
  have hy := (u.inside_limit (hh hv) hW).1
  have hne := Spring.excludes (h.spring ht) hz hw hv hW
  obtain ⟨a,ha,hr,ha'⟩ := Limit.travels hz.solution hv
  have he : compact (model p) (a 0)≠0 := by
    rw [hr]
    exact fun he => hne (h.unique _ hy ((evalu _ _).trans (finite_zero hW.ne' he).2))
  have hb := ha.trajectory he
  have hd := hb.height_pos (s:=0) (hr.symm ▸ hW)
  obtain ⟨t,ht⟩ : ∃ t, (affine (a t)).2≠(affine v).2 := by
    by_contra! he
    have hk (s : ℝ) (h' : s≠0) := extremal_force hb hd (hb.affine_moving (hd 0).ne') (hr.symm ▸ hy)
      h' (fun t => by rw [he,he])
    linarith only [hk 1 one_ne_zero,hk (-1) (by norm_num)]
  rcases lt_or_gt_of_ne ht with ht|ht
  · exact ⟨a t,ha' _,v,hv,hd _,hW,ht⟩
  exact ⟨v,hv,a t,ha' _,hW,hd _,ht⟩

theorem Well.later (h : Well p m) (ht : 0<p.field.trace m) (u : Roof p)
    (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (hs : ∀ᶠ t in atTop,z t∈u.inside) (T : ℝ) :
    ∃ t, T<t ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  obtain ⟨v,hv,w,hw',hv₀,hw₀,hl⟩ := h.heights ht u hf hz hw hs
  have hy := hs.mono (fun _ h => h.2.1)
  have hW := hz.height_pos hw
  obtain ⟨a,ha,ha',hA⟩ := Spring.visits_force hz hW hy one_ne_zero hv hv₀ hw' hw₀ (by simpa) T
  obtain ⟨b,hb,hb',hB⟩ := Spring.visits_force (s:= -1) hz hW hy (by norm_num) hw' hw₀ hv hv₀ (by simpa) a
  have hh := (h.sign_R ha').1.mp (by simpa using hA)
  have hu := (h.sign_R hb').2.mp (by simpa using hB)
  let y := fun t => m.2-(affine (z t)).2
  have hy (t : ℝ) : HasDerivAt y (-((z t).2*(vel (model p) (affine (z t))).2)) t := by
    have hv : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t :=
      (hz.affine_rate (hW t).ne').snd
    exact hv.const_sub m.2
  by_contra! hn
  have hc := FourCycles.Excursion.upcross hb (fun t _ => (hy t).differentiableAt) (by
    intro t ht ht'
    have heq := (sub_eq_zero.mp ht').symm
    have hx : (affine (z t)).1<m.1 := by
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hh => hn t (ha.trans_le ht.1) hh heq)
      intro h₁
      have he : affine (z t)=m := Prod.ext h₁ heq
      exact hz.affine_moving (hW t).ne' (he.symm ▸ (evalu _ _).symm.trans h.zero)
    rw [(hy t).deriv,←evalu,←launch_at heq,h.launch_rate]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hW t) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) h.upper)))
    (sub_nonneg.mpr hh.le)
  exact hu.not_ge (sub_pos.mp hc).le

end Chambers.Ascend