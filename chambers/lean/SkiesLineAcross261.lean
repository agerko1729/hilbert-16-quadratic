import SkiesLineSea261

/-! Reversing time and the horizontal coordinate
exchanges sink and source sheets at each test sign. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge
open Chambers.Affine Chart Wheel Trine
variable {e t i : ℝ} {z : Model}
def flip (z : Model) : Model := ⟨z.h,-z.d,z.c⟩
def axis : Matrix2 := ((-1,0),(0,1))
theorem frame (z:Model) (e t : ℝ) :
    Pushes axis 0 (-z.ramp (-e) t) ((flip z).ramp e (-t)) := by
  refine ⟨by norm_num [axis,determinant,wedge],?_⟩
  intro q
  ext <;> simp [pairH,ext_apply,act,axis,hom,flip,Model.ramp,Model.sl,Model.mix,Model.w,Chart.rect]
  ring
theorem turns (hs : z.Call (-e) t) : (flip z).Call e (-t) ∧ Access (z.ramp (-e) t) ((flip z).ramp e (-t)) := by
  have he := frame z e t
  have hm : act axis (Model.seat (-e))+0=Model.seat e := by simp [axis,Model.seat,act]
  have ht := he.sizes_eq (Model.seat (-e))
  rw [←sizes_neg,hm,hs.2] at ht
  have hv := (neg_U _).mpr hs.1
  have hg := he.regular.mpr hv
  have hr : Access (z.ramp (-e) t) (-z.ramp (-e) t) := ⟨(true,false),JoinedIn.refl hv⟩
  exact ⟨⟨hg,ht.symm⟩,hr.trans (Access.frame he hg).symm⟩
def Side (i:ℝ) (z:Model) := z.h= -1 ∧ z.d^2=1 ∧ -4≤z.c ∧ z.c< -1 ∧ 0 < i*(2+z.c)
theorem Side.op (h : Side i z) : Side i (flip z) := ⟨h.1,by simpa [flip] using h.2.1,h.2.2⟩
theorem Side.arrive (h : Side i z) (he :e∈rangeOf) (hc:z.Call e t) {s:ℝ} (hs : 0<s*t) :
   Branch i s (pair z e t) ∧ Access (z.ramp e t) (pair z e t).f := by
  have hb := pair_roots (t:=t) he h.2.2.1 h.2.2.2.1 h.2.1
  obtain ⟨hh,hk,hv⟩ := LineBridge.arrive hb rfl he.1.ne' (pair_spec he h.1 h.2.1 hb) hc
  refine ⟨⟨hh,?_,by rwa [hv]⟩,hk⟩
  unfold test pair fit
  linarith only [mul_pos h.2.2.2.2 he.1]
theorem across (h : Side i z) (hv : z.Fits) (hd : z.d*z.b<0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),Branch i (-1) (pair z e (-e)) ∧ Branch i 1 (pair (flip z) e e) ∧
      Access (pair z e (-e)).f (pair (flip z) e e).f := by
  have hr : ∀ᶠ e in 𝓝[>] (0:ℝ), e∈rangeOf := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hr,z.crossing hv (s:= -1) (by simpa using hd)] with e he hh
  rw [neg_one_mul] at hh
  obtain ⟨hp,hp'⟩ := h.arrive he hh.1 (s:= -1) (by simpa using he.1)
  obtain ⟨hs,hs'⟩ := turns hh.2.1
  rw [neg_neg] at hs hs'
  obtain ⟨hq,hq'⟩ := h.op.arrive he hs (s:=1) (by simpa using he.1)
  exact ⟨hp,hq,hp'.symm.trans ((Access.from_join hh.2.2).trans (hs'.trans hq'))⟩
theorem sink_pass (hg : i=1 ∨ i= -1) : ∃w v,Branch i (-1) w ∧ Branch i 1 v ∧ Access w.f v.f := by
  rcases hg with rfl|rfl
  · obtain ⟨e,h⟩ := (across (z:=east) (i:=1) (by norm_num [Side,east]) (.inr (.inl rfl)) (by norm_num [east,Model.b])).exists
    exact ⟨_,_,h⟩
  obtain ⟨e,h⟩ := (across (z:=west) (i:= -1) (by norm_num [Side,west]) (.inr (.inr rfl)) (by norm_num [west,Model.b])).exists
  exact ⟨_,_,h⟩
theorem sink_arrive (hg : i=1 ∨ i= -1) (h : Arrivals i 1) (hv : Bridges (Branch i (-1))) :
    Arrivals i (-1) := by
  obtain ⟨w,v,hw,hh,he⟩ := sink_pass hg
  exact Arrivals.of_one hv hw ((h _ hh).prepend he)
end Chambers.Skies.Median.LineBridge