import RimEnergy261

/-! Pairing the wings by saddle height. The conclusion excludes a
bounded rim when the forces cannot agree at a common height. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Hyperbola
open FourCycles (Params)
open FourCycles.Saddle (heightD height W left right left_spec right_spec)
open Energy
variable {p : Params} {f : Coeff} {K : Set Plane} {d e t : ℝ} {s : Scan p f K d}
  {Y : ℝ → ℝ}

structure Clock (s : Scan p f K d) (Y : ℝ → ℝ) where
  h : ℝ
  pos : 0<h
  start : Y 0=p.A
  stop : Y h=s.Y s.r
  rows : ∀ t∈Ioo 0 h, d*(Y t-p.A) ∈ Ioo 0 s.r
  cont : ContinuousOn Y (Icc 0 h)
  eqn : ∀ t∈Ioo 0 h, height p (Y t)=t
  rate : ∀ t∈Ioo 0 h, HasDerivAt Y (heightD p (Y t))⁻¹ t

def inner (s : Scan p f K (-1)) : Clock s (left p) := by
  let y := s.Y s.r
  have hy : 0<y := s.above (right_mem_Icc.mpr s.pos.le)
  have hm : y<p.A := by unfold y Scan.Y; linarith [s.pos]
  have hp := s.flow.range
  refine ⟨height p y, FourCycles.Saddle.height_pos p hp hy hm.ne, FourCycles.Saddle.left_zero p hp,
    FourCycles.Saddle.left_inv p hp hy hm.le,?_,FourCycles.Saddle.left_cont p hp hy hm,
    fun _ hx => (left_spec p hp hy hm (Ioo_subset_Ioc_self hx)).2.2.1,
    fun _ hx => (left_spec p hp hy hm (Ioo_subset_Ioc_self hx)).2.2.2⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃,_⟩ := left_spec p hp hy hm (Ioo_subset_Ioc_self ht)
  have hh := lt_of_le_of_ne h₁ (fun he => ht.2.ne' (he ▸ h₃))
  unfold y Scan.Y at hh
  constructor <;> linarith

def outer (s : Scan p f K 1) : Clock s (right p) := by
  let y := s.Y s.r
  have hy : 0<y := s.above (right_mem_Icc.mpr s.pos.le)
  have hm : p.A<y := by unfold y Scan.Y; linarith [s.pos]
  have hp := s.flow.range
  refine ⟨height p y, FourCycles.Saddle.height_pos p hp hy hm.ne', FourCycles.Saddle.right_zero p hp,
    FourCycles.Saddle.right_inv p hp hm.le,?_,FourCycles.Saddle.right_cont p hp hm,
    fun _ hx => (right_spec p hp hm (Ioo_subset_Ioc_self hx)).2.2.1,
    fun _ hx => (right_spec p hp hm (Ioo_subset_Ioc_self hx)).2.2.2⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃,_⟩ := right_spec p hp hm (Ioo_subset_Ioc_self ht)
  have hh := lt_of_le_of_ne h₂ (fun he => ht.2.ne' (he ▸ h₃))
  unfold y Scan.Y at hh
  constructor <;> linarith

namespace Clock
variable (C : Clock s Y)

def x (_ : Clock s Y) (t : ℝ) := d*(Y t-p.A)
theorem start_x : C.x 0=0 := by simp [x,C.start]
theorem stop_x : C.x C.h=s.r := by
  rw [x,C.stop,Scan.Y,add_sub_cancel_left,←mul_assoc,←pow_two,s.unit,one_mul]
theorem y (t : ℝ) : s.Y (C.x t)=Y t := by
  rw [Scan.Y,x,←mul_assoc,←pow_two,s.unit,one_mul];ring
theorem map : MapsTo C.x (Icc 0 C.h) (Icc 0 s.r) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl|ha
  · rw [C.start_x];exact left_mem_Icc.mpr s.pos.le
  rcases eq_or_lt_of_le ht.2 with rfl|hb
  · rw [C.stop_x];exact right_mem_Icc.mpr s.pos.le
  exact Ioo_subset_Icc_self (C.rows _ ⟨ha,hb⟩)
theorem valid (ht : t∈Ioo 0 C.h) : 0<Y t ∧ Y t≠p.A := by
  rw [←C.y]
  exact ⟨s.above (C.map (Ioo_subset_Icc_self ht)),s.other (C.rows _ ht).1⟩

theorem leg (he : e≠0) (he' : e^2=1) : Leg (W p ∘ Y) (s.move he ∘ C.x) e C.h := by
  refine ⟨C.pos,by simpa [C.start_x] using s.start he,by simpa [C.stop_x] using s.stop he,
    (s.move_cont he).comp (continuousOn_const.mul (C.cont.sub continuousOn_const)) C.map,
    fun _ ht => s.sign he (C.map ht),?_⟩
  intro t ht
  have hy := C.valid ht
  have hn : heightD p (Y t) ≠ 0 := by
    rcases lt_or_gt_of_ne hy.2 with h|h
    · exact (FourCycles.Saddle.heightD_left p hy.1 h).ne
    exact (FourCycles.Saddle.heightD_right p hy.1 h).ne'
  have hd : HasDerivAt C.x (d*(heightD p (Y t))⁻¹) t := ((C.rate _ ht).sub_const p.A).const_mul d
  have hv := (s.rate he he' (show C.x t∈Ioo 0 s.r from C.rows _ ht)).comp t hd
  apply hv.congr_deriv
  rw [C.y]
  simp only [comp_apply]
  field_simp
  rw [s.unit,one_mul]

def trip : Trip (W p ∘ Y) C.h where
  up := s.move one_ne_zero ∘ C.x
  down := s.move (by norm_num : (-1:ℝ)≠0) ∘ C.x
  pos := C.leg one_ne_zero (by norm_num)
  neg := C.leg (by norm_num) (by norm_num)
  cont _ ht := ((FourCycles.Saddle.TwoArcs.force_cont s.flow.forward.ne' (C.valid ht).1 (C.valid ht).2).comp
    (C.rate _ ht).continuousAt).continuousWithinAt

end Clock

theorem Shifted.matched (u : Shifted f p) (h : Guard f K) (hf : (zeros f).Finite) :
    ∃ l r, 0<l ∧ l<p.A ∧ p.A<r ∧ height p l=height p r ∧ W p l=W p r := by
  obtain ⟨s⟩ := u.scan h hf (by norm_num : (-1:ℝ)^2=1)
  obtain ⟨t⟩ := u.scan h hf (by norm_num : (1:ℝ)^2=1)
  let v := inner s
  let w := outer t
  have he (e : ℝ) (he : e≠0) : (s.move he ∘ v.x) 0=(t.move he ∘ w.x) 0 := by
    simp only [comp_apply,v.start_x,w.start_x,s.join t he]
  obtain ⟨x,hx,hg⟩ := v.trip.matched w.trip (he _ _) (he _ _)
  have hl := Ioo_subset_Ioo_right (min_le_left _ _) hx
  have hr := Ioo_subset_Ioo_right (min_le_right _ _) hx
  exact ⟨_,_,(v.valid hl).1,by linarith [(v.rows _ hl).1],by linarith [(w.rows _ hr).1],
    (v.eqn _ hl).trans (w.eqn _ hr).symm,hg⟩

end Chambers.Wheel.Hyperbola
