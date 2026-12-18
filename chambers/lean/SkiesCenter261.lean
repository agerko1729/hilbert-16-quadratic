import SkiesDisk261
import SkiesWall261

/-! Reversal on the upper side and reflection on the lower
side put both comparisons into the same centered chart. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies Chart FourRoots
variable (w : Data)
def Est : Drift := ⟨w.k,w.v,w.B,w.C⟩
def Wst : Drift := ⟨w.k,w.A,-w.B,-w.C⟩
def bal := (w.A+w.v)*((w.k+1)*(w.v-w.A)+w.k*(w.B+w.C))
def posFlip : Matrix2 := ((1,0),(0,-1))
def negFlip : Matrix2 := ((-1,0),(0,1))
def eastBase : Plane := (-w.v,-1/w.v)
def westBase : Plane := (-w.A,-1/w.A)

theorem balance : w.U₂ w.v=w.bal-w.d := by unfold U₂ N bal;ring
theorem eat : act posFlip w.r+w.eastBase=0 := by rw [w.mark];ext <;> simp [act,posFlip,eastBase]
theorem wat : act negFlip w.p+w.westBase=0 := by rw [w.pole];ext <;> simp [act,negFlip,westBase,neg_div]

namespace Roots
variable {w} (h : w.Roots)
include h

theorem eg : w.Est.Good w.A := ⟨h.k,h.v,h.posA,add_pos h.v h.posB,add_pos h.v h.hC,h.hA,h.hB.trans h.hA⟩
theorem wg : w.Wst.Good w.v := ⟨h.k,h.posA,h.v,sub_pos.mpr h.hA,sub_pos.mpr (h.hB.trans h.hA),
  (neg_neg_of_pos h.posB).trans h.v,(neg_neg_of_pos h.hC).trans h.v⟩

theorem ePush (hd : w.d=0) : Pushes posFlip w.eastBase w.f (w.Est.f w.A) := by
  refine ⟨by simp [posFlip,determinant,wedge],?_⟩
  intro z
  unfold f F
  rw [h.one.rectangle]
  ext <;> simp [posFlip,eastBase,Est,Drift.f,Drift.W,Drift.c,pairH,ext_apply,act,hom,rect,row,m,N,hd,Row.data,
    Duet.Hyper.Data.c,Duet.Hyper.Data.e,Duet.Hyper.Data.j,Duet.Hyper.Data.d] <;> field_simp [h.v.ne'] <;> ring

theorem wPush (hd : w.U₂ w.v=0) : Pushes negFlip w.westBase (-w.f) (w.Wst.f w.v) := by
  have he : w.d=w.bal := by rw [w.balance] at hd; linarith only [hd]
  refine ⟨by simp [negFlip,determinant,wedge],?_⟩
  intro z
  unfold f F
  rw [h.one.rectangle]
  ext <;> simp [negFlip,westBase,Wst,Drift.f,Drift.W,Drift.c,pairH,ext_apply,act,hom,rect,row,m,N,he,bal,Row.data,
    Duet.Hyper.Data.c,Duet.Hyper.Data.e,Duet.Hyper.Data.j,Duet.Hyper.Data.d] <;> field_simp [h.posA.ne'] <;> ring

theorem eside {K : Set Plane} (hc : Binest.Circle w.f w.r K) : Wheel.place posFlip w.eastBase '' K ⊆ w.Est.strip := by
  rintro _ ⟨x,hx,rfl⟩
  have hy : 0< -x.2 := neg_pos.mpr ((h.east_need hc.orbit hc.around).2.2 _ hx)
  have he : w.Est.Y (Wheel.place posFlip w.eastBase x)= -x.2 := by simp [Drift.Y,Est,Wheel.place,act,posFlip,eastBase,neg_div]
  unfold Drift.strip;rw [mem_ofPred_eq,he]
  exact ⟨hy,add_pos zero_lt_one (mul_pos h.posB hy),add_pos zero_lt_one (mul_pos h.hC hy)⟩

theorem wside {K : Set Plane} (hc : Binest.Circle w.f w.p K) : Wheel.place negFlip w.westBase '' K ⊆ w.Wst.strip := by
  rintro _ ⟨x,hx,rfl⟩
  have hb := (h.west_need hc.orbit hc.around).2.2 _ hx
  have hy := inv_pos.mp (h.posB.trans hb)
  have he : w.Wst.Y (Wheel.place negFlip w.westBase x)=x.2 := by simp [Drift.Y,Wst,Wheel.place,act,negFlip,westBase,neg_div]
  unfold Drift.strip;rw [mem_ofPred_eq,he]
  have hq (B : ℝ) (hh : B<x.2⁻¹) : 0<1+ -B*x.2 := by
    rw [←one_div,lt_div_iff₀ hy] at hh
    linarith only [hh]
  exact ⟨hy,hq _ hb,hq _ (h.hB.trans hb)⟩

end Roots
end Chambers.Trine.Data