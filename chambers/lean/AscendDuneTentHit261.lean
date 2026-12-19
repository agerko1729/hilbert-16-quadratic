import AscendDuneTentCap261
import AscendRoofHit261

/-! A trajectory in a strict lower comparison region
cannot tend to either of its two infinity equilibria.
Use independent logarithmic weights at the two ends. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Tent
open FourCycles (Params)
variable {p : Params} (u : Tent p) {v : Space} {z : ℝ → Space}

theorem grows (hv : v=west ∨ 0<u.limitRate 2 v) : ∃ n, 2<n ∧ 0<u.limitRate n v := by
  rcases hv with rfl|ht
  · have hq := u.region.left
    refine ⟨3+1/p.q,by linarith [one_div_pos.mpr hq],?_⟩
    simp [limitRate,radial,hom,model,west]
    field_simp
    nlinarith only [hq,sq_pos_of_pos hq]
  have hc : Continuous (fun n => u.limitRate n v) := by unfold limitRate;fun_prop
  exact (eventually_mem_nhdsWithin.and
    ((hc.continuousAt.eventually_mem (Ioi_mem_nhds ht)).filter_mono
      (show 𝓝[>] (2:ℝ)≤𝓝 2 from nhdsWithin_le_nhds))).exists

theorem finite_point (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z)
    (hs : ∀ᶠ t in atTop, z t∈u.inside) : ∃ v∈Limit.omega z, 0<v.2 := by
  by_contra! hn
  have he : ∀ v∈Limit.omega z, v.2=0 := fun v hv =>
    le_antisymm (hn v hv) (Limit.in_disk hz.solution hv).2
  obtain ⟨a,ha,hz',ht⟩ := Limit.end_eq hz.solution (Limit.equator_end hz.solution hf he)
  have hw : a.2=0 := he _ ht.mapClusterPt
  have hm := mem_closure_of_tendsto ht hs
  obtain ⟨n,hn,hpos⟩ := u.grows (u.fixed_cap hm hw ha hz')
  have hd := u.boundary_rate (n:=n) ht hw (u.limit_cap hm hw).1 (hs.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and (hd.eventually (Ioi_mem_nhds hpos)))
  have hr (s : ℝ) (hs : T≤s) := u.log_rate hz n s (hT _ hs).1.1 (hT _ hs).1.2.1 (hT _ hs).1.2.2
  have hh : MonotoneOn (u.barrier n ∘ z) (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun s h => (hr s h).continuousAt.continuousWithinAt)
      (fun s h => (hr s (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro s hs
    have h := interior_subset hs
    rw [(hr s h).deriv]
    exact (hT s h).2.le.trans (u.le_rate (hT s h).1)
  have hstay : ∀ᶠ t in atTop,z t∈u.level n (u.barrier n (z T)) :=
    (eventually_ge_atTop T).mono fun t ht => ⟨hz.mem _,(hT _ ht).1,hh (show T≤T from le_rfl) ht ht⟩
  exact (u.away hn (mem_closure_of_tendsto ht hstay)).1.ne' hw

end Chambers.Bautin.Sky.Tent

/-! A nonstationary motion in a lower comparison
region makes arbitrarily late excursions to both sides
of the source ordinate. -/
open Set Filter
open scoped Topology

namespace Chambers.Ascend.Dune
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Tent)
variable {p : Params} {m : Plane} {z : ℝ → Space}

theorem Bay.spring (h:Bay p m) (ht:0<p.field.trace m):vel (model p) m=0 ∧ 0<det (model p) m ∧ 0<tr (model p) m := 
 ⟨(evalu ..).symm.trans h.zero,(determinant ..).symm.trans_gt h.positive,(trace ..).symm.trans_gt ht⟩
theorem Bay.tent_heights (h : Bay p m) (ht : 0<p.field.trace m) (u : Tent p)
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

theorem Bay.tent_later (h : Bay p m) (ht : 0<p.field.trace m) (u : Tent p)
    (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (hs : ∀ᶠ t in atTop,z t∈u.inside) (T : ℝ) :
    ∃ t, T<t ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  obtain ⟨v,hv,w,hw',hv₀,hw₀,hl⟩ := h.tent_heights ht u hf hz hw hs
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

end Chambers.Ascend.Dune

/-! Every positive launch through the source up to
the strict comparison graph has an ascending return. -/
open Set Filter Function
open scoped Topology

namespace Chambers.Ascend.Dune
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Tent)
variable {p : Params} {m : Plane} {z : ℝ → Space} {x : ℝ}

theorem Bay.after_hit (h : Bay p m) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ d, 0<d ∧ ∀ t∈Ioo 0 d, m.2<(affine (z t)).2 := by
  have hv : HasDerivAt (fun t => (affine (z t)).2) ((z 0).2*(vel (model p) (affine (z 0))).2) 0 :=
    (hz.affine_rate hw.ne').snd
  let y := fun t => (affine (z t)).2-m.2
  have hpos : 0<deriv y 0 := by
    rw [(hv.sub_const _).deriv,h₀,←evalu,h.launch_rate]
    exact mul_pos hw (mul_pos hx h.upper)
  have he : y 0=0 := by simp [y,h₀,launch]
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos he
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), m.2<(affine (z t)).2 := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    exact sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hn))))
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp hr

namespace Bay
variable (h : Bay p m)
def tent (_h : Bay p m) (u : Tent p) := u.path m.2-m.1
theorem tent_at (u : Tent p) (x : ℝ) : launch m x∈u.sector ↔ x<h.tent u := by
  change 0<(launch m x).2 ∧ 0<u.span (launch m x) ↔ _
  have he : (launch m x).2=m.2 := by simp [launch]
  rw [u.span_eq _ (he.symm ▸ h.upper),he,mul_pos_iff_of_pos_right h.upper]
  simp only [h.upper,true_and,tent]
  change 0<u.path m.2-(m.1+x) ↔ _
  constructor <;> intro hh <;> linarith only [hh]


theorem tent_stay (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (u : Tent p) (hx : x≤h.tent u) (h₀ : affine (z 0)=launch m x) :
    ∀ t, 0<t → z t∈u.inside := by
  intro t ht
  rcases hx.lt_or_eq with e|e
  · exact u.remains hz ⟨hw,h₀.symm ▸ (h.tent_at u _).mpr e⟩ ht.le
  have hy : 0<(affine (z 0)).2 := by rw [h₀];simpa [launch] using h.upper
  have he : u.span (affine (z 0))=0 := by
    rw [u.span_eq _ hy,h₀,e]
    simp [launch,tent]
  have hd := u.span_rate hz 0 hw hy
  have hu := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0<deriv (fun t => u.span (affine (z t))) 0 by
      rw [hd.deriv,he,mul_zero,zero_sub]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hw hy) (u.neg hy))) he
  have hh := (hz.affine_rate hw.ne').continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)
  obtain ⟨a,ha,hh,hu⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r∈Ioo 0 t from Ioo_mem_nhdsGT ht).and
    ((hh.and hu).filter_mono nhdsWithin_le_nhds)).exists
  exact u.remains hz ⟨hz.height_pos hw a,hh,sign_eq_one_iff.mp (hu.trans (sign_pos (sub_pos.mpr ha.1)))⟩ ha.2.le

theorem tent_hit (ht : 0<p.field.trace m) (u : Tent p)
    (hf : (Limit.fixed (model p)).Finite) (hx : x∈Ioc 0 (h.tent u)) :
    ∃ z : ℝ → Space, ∃ t, Trajectory (model p) z ∧ 0<(z 0).2 ∧ 0<t ∧
      affine (z 0)=launch m x ∧ affine (z t)=launch m (rayReturn p.field m x) ∧
      HasRay p.field m x ∧ rayReturn p.field m x<h.tent u := by
  obtain ⟨z,hz₀,hz⟩ := Solution.complete (model p) (Lift.up_disk (launch m x))
  have h₀ : affine (z 0)=launch m x := by rw [hz₀,Lift.affine_up]
  have hw : 0<(z 0).2 := by rw [hz₀];exact Wheel.up_pos _
  have hv : compact (model p) (z 0)≠0 := by
    intro he
    have hh := congrArg Prod.snd (finite_zero hw.ne' he).2
    rw [h₀,←evalu,h.launch_rate] at hh
    exact (mul_pos hx.1 h.upper).ne' hh
  have hz := hz.trajectory hv
  have hs := h.tent_stay hz hw u hx.2 h₀
  have hW := hz.height_pos hw
  obtain ⟨a,ha,ha'⟩ := h.after_hit hz hw hx.1 h₀
  obtain ⟨b,hb,hb₁,hb₂⟩ := h.tent_later ht u hf hz hw ((eventually_gt_atTop 0).mono hs) a
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hW t).ne').continuousAt
  let S := Icc a b ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  obtain ⟨t,ht,hm⟩ := hk.exists_isLeast ⟨b,⟨hb.le,le_rfl⟩,hb₁.le,hb₂⟩
  have hp := ha.trans_le ht.1.1
  have hr : m.1<(affine (z t)).1 := lt_of_le_of_ne ht.2.1 (fun e =>
    hz.affine_moving (hW t).ne' (by rw [Prod.ext e.symm ht.2.2,←evalu,h.zero]))
  let y := (affine (z t)).1-m.1
  have hy : affine (z t)=launch m y := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo 0 t, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : a≤s := le_of_not_gt (fun e => (ha' _ ⟨hs.1,e⟩).ne' hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.2.not_ge (hm ⟨⟨hs',hs.2.le.trans ht.1.2⟩,hc,hy⟩)
  have he := clock_hit hz hW hp hh
  rw [h₀,hy,model_field] at he
  have hy' : 0<y := sub_pos.mpr hr
  have heq := rayReturn_eq hy' he
  have hhit : HasRay p.field m x :=
    ⟨hx.1,heq.trans_gt hy',by rw [h.launch_rate];exact (mul_pos hx.1 h.upper).ne',
     by rw [heq,h.launch_rate];exact (mul_pos hy' h.upper).ne',by rwa [heq]⟩
  rw [heq]
  exact ⟨z,t,hz,hw,hp,h₀,hy,hhit,(h.tent_at u y).mp (hy ▸ (hs _ hp).2)⟩

end Bay
end Chambers.Ascend.Dune