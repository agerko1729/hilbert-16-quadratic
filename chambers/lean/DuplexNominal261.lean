import DuplexTube261
import DuplexReach261
import TraceFrame261

/-! An exact affine identification of the first simultaneous
weak-focus sample with the low-index two-equilibrium chart. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open Chambers.Fence.Fact Chambers.Fence.Fact.Shape
open Chambers.Affine
open Dual.Tied (wall Access)
variable {u : Shape} {b : ℝ}

def seed : Shape := ⟨1/4,1,0,7⟩
def P : Plane := (-1,-1)
def Q : Plane := (1,1)
def basis : Matrix2 := ((2,2),(-6,2))
def raw (t : ℝ) := (1/2:ℝ) • reflect (seed.F t)
def marks (t : ℝ) : TraceWall.S := (raw t,P,Q)
theorem marks_cont : Continuous marks := by
  have hh := reflect_cont.comp seed.cont
  have h : Continuous raw := (show Continuous (fun _ : ℝ => (1/2:ℝ)) from continuous_const).smul hh
  exact h.prodMk continuous_const

theorem on (hb : b∈Ioc (3/2:ℝ) 2) : Active seed b := by
  constructor
  · constructor <;> norm_num [seed]
  · norm_num [width,seed]
    nlinarith only [hb.1,hb.2,mul_nonneg (show 0≤2+b by linarith only [hb.1]) (sub_nonneg.mpr hb.2)]
  · norm_num [start,d,seed];exact hb.1
  norm_num [stop,d,seed];exact hb.1

theorem push : Pushes basis P (Dual.F 2 (-1) (-2)) (raw (3/2)) := by
  constructor
  · norm_num [basis,determinant,wedge]
  intro z
  change hom (raw (3/2)) (act basis z.1+z.2 • P) z.2=act basis (hom (Dual.F 2 (-1) (-2)) z.1 z.2)
  ext <;> simp [act,basis,P,hom,Dual.F,Double.secant,raw,reflect,F,seed,curve,Offset.Raw.make,d] <;> ring

theorem frame : JoinedIn wall (Dual.Tied.point (2,-1,-2)) (marks (3/2)) := by
  have hu := Dual.Tied.good (ChamberDoublePlane.band_subset _ (Dual.Tied.location (some (.low,false))))
  change TraceWall.Wall (Dual.F 2 (-1) (-2)) 0 Dual.second 1 (-1) at hu
  have hm := hu.path push (by norm_num [basis,determinant,wedge])
  have he : act basis Dual.second+P=Q := by ext <;> norm_num [act,basis,Dual.second,P,Q]
  rw [act_zero,zero_add,he] at hm
  exact hm

theorem marked (hb : b∈Ioc (3/2:ℝ) 2) : marks b∈wall := by
  have hg : reflect (seed.F b)∈U := (reflect_U _).mpr ((on hb).low (by norm_num [seed]))
  have hh : raw b∈U := (joined_scale hg (by norm_num : 0<(1/2:ℝ))).target_mem
  change TraceWall.Wall (raw b) P Q 1 (-1)
  refine ⟨simple_of_mem hh,fun he => no_event hh (.inr (.inl he)),TraceWall.fair_of_mem hh,
    ⟨?_,?_,?_,one_ne_zero⟩,⟨?_,?_,?_,by norm_num⟩,by norm_num [P,Q,Prod.ext_iff],?_⟩
  · ext <;> simp [vel,hom,P,raw,reflect,F,seed,curve,Offset.Raw.make,d];ring
  · simp [tr,P,raw,reflect,F,seed,curve,Offset.Raw.make,d];linarith only [hb.1]
  · simp [det,P,raw,reflect,F,seed,curve,Offset.Raw.make,d];linarith
  · ext <;> simp [vel,hom,Q,raw,reflect,F,seed,curve,Offset.Raw.make,d];ring
  · simp [tr,Q,raw,reflect,F,seed,curve,Offset.Raw.make,d];linarith only [hb.1]
  · simp [det,Q,raw,reflect,F,seed,curve,Offset.Raw.make,d];linarith
  exact fun _ he => (no_event hh (.inl ⟨_,he.1,.inr he.2⟩)).elim

theorem origin : Access (reflect (seed.F 2)) (2,-1,-2) := by
  have hg := (reflect_U _).mpr ((on (b:=2) (by norm_num)).low (by norm_num [seed]))
  refine ⟨marks 2,joined_scale hg (by norm_num : 0<(1/2:ℝ)),?_⟩
  apply JoinedIn.trans _ frame.symm
  have h : (3/2:ℝ)≤2 := by norm_num
  have hp := ((convex_Icc (𝕜:=ℝ) (3/2) 2).isPathConnected (nonempty_Icc.mpr h)).image marks_cont
  apply (hp.joinedIn _ (mem_image_of_mem _ (right_mem_Icc.mpr h)) _
    (mem_image_of_mem _ (left_mem_Icc.mpr h))).mono
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with rfl|h'
  · exact frame.target_mem
  exact marked ⟨h',ht.2⟩

theorem Active.access (h : Active u b) (hl : u.q≤1/3) :
    Access (reflect (u.F b)) (2,-1,-2) :=
  origin.prepend (orient_joined (false,true) (h.join (on (by norm_num)) hl (by norm_num [seed])))
end Chambers.Fence.Two
