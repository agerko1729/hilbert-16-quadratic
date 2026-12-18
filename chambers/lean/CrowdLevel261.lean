import CrowdCode261

/-! Every orbit above an equilibrium in a rectangular
vertical projection lies wholly above it. Otherwise the
horizontal chord through that station would have zero
angular velocity about the marked equilibrium. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Binest (Circle Disk)
open FourCycles.Perko.Chart (frame height)
variable {p : Offset.Raw} {K : Set Plane} {m u v : Plane}

theorem height_ext (hu : vel p.make u=0) (hy : u.2≠0) (he : v.2=u.2) (hv : (vel p.make v).2=0) : v=u := by
  have hh := congrArg Prod.snd hu
  simp [vel,hom,Offset.Raw.make,he] at hh hv
  exact Prod.ext (mul_right_cancel₀ hy (by linarith only [hh,hv])) he

theorem higher (h : Circle p.make m K) (hu : vel p.make u=0) (hy : u.2≠0) (hm : u.2<m.2)
    (hv : v∈K) : u.2<v.2 := by
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,he⟩ := h.orbit
  let L : FourCycles.Loop (field p.make) := ⟨z,hz,hn,T,hT,hper⟩
  have hh : FourCycles.Surrounds (range L.z) m := he.symm ▸ h.around
  have hB : (field p.make).T frame.v=0 := Parity.horiz p
  have hmin (s : ℝ) : u.2≤(z s).2 := by
    by_contra! h₁
    obtain ⟨r,hr⟩ := (frame.surrounds_level hh).2
    obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := frame.foot_straddled hB L (c:=frame.y u)
      ⟨s,by rw [height,height];exact h₁⟩ ⟨r,(by rw [height,height];exact hm : frame.y u<frame.y m).trans hr⟩
    have hs := frame.slope_ne hB L a
    rw [ha] at hs
    have hx := frame.normal_from_foot hB (p:=u) rfl hs
    rw [field_eval,hu,height] at hx
    have hfoot := sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left hs)
    have hj : u∈frame.chords L := ⟨a,b,ha,hb,hfoot.symm ▸ ha'.le,hfoot.symm ▸ hb'.le⟩
    have hn : u≠m := fun he => hm.ne (congrArg Prod.snd he)
    have hd := frame.chords_angular hB L hh ((field_eval _ _).trans h.zero) hj hn
    simp [FourCycles.Field.angular,field_eval,hu,FourCycles.wedge] at hd
  obtain ⟨r,rfl⟩ := he.symm ▸ hv
  apply (hmin r).lt_of_ne
  intro e
  have hl : IsLocalMin (fun t=>(z t).2) r := Eventually.of_forall fun t => e.symm.trans_le (hmin t)
  have hd : HasDerivAt (fun t=>(z t).2) (vel p.make (z r)).2 r := by rw [←field_eval];exact (hz r).snd
  have ht := height_ext hu hy e.symm (hl.hasDerivAt_eq_zero hd)
  apply h.moving (he ▸ mem_range_self r)
  rw [ht,hu]

theorem higher_disk (h : Circle p.make m K) (hu : vel p.make u=0) (hy : u.2≠0) (hm : u.2<m.2)
    (hv : v∈Disk m K) : u.2<v.2 := by
  obtain ⟨v,hv,r,hr,rfl⟩ := hv
  have hh := higher h hu hy hm hv
  rcases hr.1.eq_or_lt with rfl|hr'
  · simpa
  change _<m.2+r*(v.2-m.2)
  linarith only [mul_lt_mul_of_pos_left hh hr',mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hr.2)]
end Chambers.Fence.Crowd
