import AscendDuneCross261
import AscendDuneTentHit261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace TentWall
open Eaves

open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Tent Flight)
variable {p : Params} {m : Plane} {G : Orbit} {x y : ℝ} {z : ℝ → Space}
theorem within (h : Bay p m) (u : Tent p) (hpos : 0<h.tent u) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) : G⊆u.sector := by
  obtain ⟨r,hr,hl⟩ : ∃ r, 0<r ∧ launch m (-r)∈G := by
    obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
    let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
    simpa only [neg_one_mul] using NestAnnulus.ray_hit L hs (-1) (by norm_num)
  have h₁ := (h.tent_at u _).mpr ((neg_neg_of_pos hr).trans hpos)
  obtain ⟨z,T,hz,hz'⟩ := Lift.of_periodic (f:=model p) (model_field p ▸ hp)
  have hv : Lift.up (launch m (-r))∈range z := hz'.symm ▸ mem_image_of_mem _ hl
  obtain ⟨t,ht⟩ := hv
  have hh : z t∈u.inside := by
    rw [ht]
    exact ⟨Wheel.up_pos _,by rwa [Lift.affine_up]⟩
  intro a ha
  obtain ⟨s,hs⟩ : Lift.up a∈range z := hz'.symm ▸ mem_image_of_mem _ ha
  obtain ⟨b,hb,he⟩ := hz.periodic.exists_mem_Ico hz.pos s t
  have hw : affine (z s)∈u.sector := by
    simpa [←he] using (u.remains hz.toTrajectory hh hb.1).2
  rwa [hs,Lift.affine_up] at hw

theorem exterior (h : Bay p m) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) (hm : launch m x∈G) (hx : 0<x)
    (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (h₀ : affine (z 0)=launch m y) (hy : x<y) : ∀v∈Limit.omega z,0<v.2→affine v≠m := by
  obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
  let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
  let B := Perko.Chart.frame
  obtain ⟨r⟩ := NestAnnulus.radius L (horiz p) h.zero hs
  have he := NestAnnulus.unique_hit L (horiz p) h.zero hs r.pos hx r.hit hm
  have hout : affine (z 0)∉B.chords L := by
    rw [h₀,r.interval y (hx.trans hy).le,he]
    exact hy.not_ge
  have hin : m∈B.chords L \ range L.z := by
    refine ⟨?_,?_⟩
    · simpa only [show launch m 0=m by simp [launch]] using (r.interval 0 le_rfl).mpr r.pos.le
    rintro ⟨t,ht⟩
    exact L.regular t (ht.symm ▸ h.zero)
  have ho := B.open_disk (horiz p) L
  have hpos := hz.height_pos hw
  intro w hw' hh he'
  have hW := (Wheel.chart_cont hh).eventually_mem (ho.mem_nhds (he'.symm ▸ hin))
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_closure_iff_nhds.mp (omega_future hw') _ hW
  exact hout ((clock_chords hz hpos (horiz p) L t 0).mp ha.1)

theorem heights (h : Bay p m) (u : Tent p)
    (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (ht : ∀v∈Limit.omega z,0<v.2→affine v≠m)
    (hs : ∀ᶠ t in atTop, z t∈u.inside) :
    ∃ v∈Limit.omega z, ∃ w∈Limit.omega z, 0<v.2 ∧ 0<w.2 ∧ (affine v).2<(affine w).2 := by
  obtain ⟨v,hv,hW⟩ := u.finite_point hf hz hs
  have hh := Wheel.omega_sub isClosed_closure (hs.mono (fun _ h => subset_closure h))
  have hy := (u.inside_limit (hh hv) hW).1
  have hne := ht _ hv hW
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

theorem later (h : Bay p m) (u : Tent p)
    (hf : (Limit.fixed (model p)).Finite) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (ht : ∀v∈Limit.omega z,0<v.2→affine v≠m)
    (hs : ∀ᶠ t in atTop,z t∈u.inside) (T : ℝ) :
    ∃ t, T<t ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  obtain ⟨v,hv,w,hw',hv₀,hw₀,hl⟩ := heights h u hf hz hw ht hs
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

theorem hit (h : Bay p m) (H : Cross p m y) (ht : y<x) (u : Tent p)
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
  obtain ⟨b,hb,hb₁,hb₂⟩ := later h u hf hz hw
    (exterior h H.periodic H.surrounds H.launch_mem H.ray.pos hz hw h₀ ht) ((eventually_gt_atTop 0).mono hs) a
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


end TentWall
open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent)
theorem no_tent (h : Bay c m) (hp : Pure (model c)) (hd : Climbs c m)
    (u : Tent c) (hp' : 0<h.tent u) : False := by
  obtain ⟨x,hx,hr⟩ := hd
  let R := h.tent u
  have ht : x<R := (h.tent_at u _).mp (TentWall.within h u hp' hx.periodic hx.surrounds hx.launch_mem)
  have hf := Limit.simple_finite_fixed (fun a ha => (hp a ha).ne') h.region.infinity
  have hc {r : ℝ} (he : r∈Ioc x R) := TentWall.hit h hx he.1 u hf ⟨hx.ray.pos.trans he.1,he.2⟩
  have ha (r) (he : r∈Icc x R) : HasRay c.field m r := by
    rcases eq_or_lt_of_le he.1 with rfl|hg
    · exact hx.ray
    obtain ⟨_,_,_,_,_,_,_,h₁,_⟩ := hc ⟨hg,he.2⟩
    exact h₁
  obtain ⟨_,_,_,_,_,_,_,_,h₁⟩ := hc ⟨ht,le_rfl⟩
  obtain ⟨t,hs,he,hg⟩ := find_cross false (f:=Δ c m) ht
    (fun y hy=>((ha y hy).regular h.zero).1.sub analyticAt_id)
    ⟨(sub_eq_zero.mpr hx.fix).ge,(sub_neg.mpr h₁).le⟩
  exact (hr t hs.1 ⟨h.zero,h.upper,ha _ hs,sub_eq_zero.mp he⟩).not_ge hg


end Chambers.Ascend.Dune
