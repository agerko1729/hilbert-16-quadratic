import SinkAbsent261
import PositiveWheel261
import SimpleLimit261

/-! Opposite sides of a rectangular chart. Reflection in the origin
    together with time reversal preserves the leading pair. -/
open Set
noncomputable section
namespace Chambers.Fence
open Affine
open Offset (Raw)
open Tests (chart)
variable {p : Raw} {m : Plane}

theorem Oval.infinity (h : Oval p) : ¬badInfinity p.make := by
  rintro ⟨⟨x,y⟩,hn,ha,hb⟩
  have hy : y=0 := by
    by_contra hy
    have he : ang p.make (x,y) = y^3*lead p (x/y) := by
      simp [ang,hom,Raw.make,lead];field_simp;ring
    rw [he] at ha
    exact mul_ne_zero (pow_ne_zero 3 hy) (h.positive _).ne' ha
  subst y
  have hx : x≠0 := fun he => hn (by subst x;rfl)
  rcases hb with hb|hb
  · have he := congrArg Prod.fst hb
    simp [hom,Raw.make,hx,h.lo.ne'] at he
  have hv : 1-p.q ≠ 0 := (sub_pos.mpr h.hi).ne'
  simp [turn,Raw.make,hx,hv] at hb

def opp (p : Raw) : Raw := {p with d := -p.d, e := -p.e}
@[simp] theorem opp_opp (p : Raw) : opp (opp p)=p := by simp [opp]
theorem Oval.opp (h : Oval p) : Oval (opp p) := ⟨h.lo,h.hi,h.gap,h.offset⟩
@[simp] theorem opp_vel (p : Raw) (m : Plane) : vel (opp p).make (-m)=vel p.make m := by
  ext <;> simp [opp,vel,hom,Raw.make]
@[simp] theorem opp_det (p : Raw) (m : Plane) : det (opp p).make (-m)=det p.make m := by
  simp [opp,det,Raw.make];ring
@[simp] theorem opp_tr (p : Raw) (m : Plane) : tr (opp p).make (-m)= -tr p.make m := by
  simp [opp,tr,Raw.make];ring

theorem opp_frame (p : Raw) : Pushes (-Id2) 0 ((-1:ℝ) • p.make) (opp p).make := by
  constructor
  · norm_num [determinant,wedge,Id2]
  intro z
  change hom (opp p).make (act (-Id2) z.1+z.2 • 0) z.2 =
    act (-Id2) (hom ((-1:ℝ) • p.make) z.1 z.2)
  ext <;> simp [act,Id2,opp,hom,Raw.make] <;> ring

def Carries (p : Raw) (m : Plane) := (chart p).HasOrbit m

theorem carries_iff : Carries p m ↔ ∃ G, (field p.make).PeriodicOrbit G ∧ FourCycles.Surrounds G m := by
  rw [Tests.spec];rfl

theorem Carries.opp (h : Carries p m) : Carries (opp p) (-m) := by
  obtain ⟨G,hG,hs⟩ := carries_iff.mp h
  let a := clockChange p.make (-1) (by norm_num)
  let b := (opp_frame p).conjugacy
  have he : b.map (a.map m) = -m := by
    change act (-Id2) m+0 = -m
    ext <;> simp [act,Id2]
  exact carries_iff.mpr ⟨_,b.periodic (a.periodic hG),he ▸ FourCycles.Conjugacy.surrounds_map b.map
    (FourCycles.Conjugacy.surrounds_map a.map hs)⟩

theorem carries_opp : Carries (opp p) (-m) ↔ Carries p m :=
  ⟨fun h => by simpa using h.opp, Carries.opp⟩

theorem side {G : Set Plane} (hG : (field p.make).PeriodicOrbit G)
    (hS : FourCycles.Surrounds G m) :
    (0<m.2 ∧ ∀ z∈G,0<z.2) ∨ (m.2<0 ∧ ∀ z∈G,z.2<0) := by
  rw [Tests.spec] at hG
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩ := hG
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hn,T,hT,hper⟩
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := FourCycles.Perko.Chart.frame.surrounds_level (L:=L) hS
  simp only [FourCycles.Perko.Chart.height] at hs ht
  rcases FourCycles.Perko.Chart.half_plane L with h|h
  · exact .inl ⟨(h s).trans hs,fun _ ⟨v,hv⟩ => hv ▸ h v⟩
  exact .inr ⟨ht.trans (h t),fun _ ⟨v,hv⟩ => hv ▸ h v⟩

end Chambers.Fence
