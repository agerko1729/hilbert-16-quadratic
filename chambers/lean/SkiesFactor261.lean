import SkiesNet261

/-! Two affine secants factor the horizontal excess velocity.
The nonextreme pair lies on the second secant. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Chart Skies FourRoots
variable (w : Data)

def splitLine (x : Plane) := x.1+w.B+w.C-w.B*w.C*x.2
def bridgeLine (x : Plane) := x.1+w.A-w.v+w.A*w.v*x.2
def excess := w.phase+w.B*w.C
def driftQ (x : Plane) := x.1*x.2+1
def deltaL (x : Plane) := w.k*w.bridgeLine x*w.splitLine x+w.phase*driftQ x

theorem flowQ (x : Plane) :
    driftQ x=w.splitLine x*x.2+(1-w.B*x.2)*(1-w.C*x.2) := by unfold driftQ splitLine;ring
theorem split_mix (x p : Plane) (t : ℝ) :
    w.splitLine (p+t • (x-p))=(1-t)*w.splitLine p+t*w.splitLine x := by simp [splitLine];ring
theorem cSplit : Continuous w.splitLine := by unfold splitLine;fun_prop
theorem cBridge : Continuous w.bridgeLine := by unfold bridgeLine;fun_prop
theorem second_mix (x p : Plane) (t : ℝ) : (p+t • (x-p)).2=(1-t)*p.2+t*x.2 := by simp;ring

namespace Roots
variable {w} (h : w.Roots) {p x : Plane} {K : Set Plane}
include h

theorem every_zero (hx : vel w.f x=0) : x=w.p ∨ x=w.q ∨ x=w.r ∨ x=w.s :=
  h.one.all ((Tilt.fixed _ _).subset hx)
theorem move (x : Plane) :
    vel w.f x=(w.k*w.bridgeLine x*w.splitLine x+w.excess*driftQ x,driftQ x) := by
  unfold f F
  rw [h.one.rectangle]
  ext <;> simp [vel,hom,rect,row,bridgeLine,splitLine,excess,phase,tilt₀,driftQ,Row.data,
    Duet.Hyper.Data.c,Duet.Hyper.Data.e,Duet.Hyper.Data.j,Duet.Hyper.Data.d] <;> ring

theorem splitP : w.splitLine w.p<0 := by
  have he : w.splitLine w.p= -(w.A-w.B)*(w.A-w.C)/w.A := by
    rw [w.pole];unfold splitLine;dsimp;field_simp [h.posA.ne'];ring
  rw [he];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr h.hA))
    (sub_pos.mpr (h.hB.trans h.hA))) h.posA

theorem splitR : 0<w.splitLine w.r := by
  have he : w.splitLine w.r=(w.v+w.B)*(w.v+w.C)/w.v := by
    rw [w.mark];unfold splitLine;dsimp;field_simp [h.v.ne'];ring
  rw [he];exact div_pos (mul_pos (add_pos h.v h.posB) (add_pos h.v h.hC)) h.v

theorem splitS : w.splitLine w.s=0 := by
  rw [w.seat];unfold splitLine;dsimp;field_simp [h.posB.ne'];ring
theorem bridgeS : 0<w.bridgeLine w.s := by
  have he : w.bridgeLine w.s=(w.A-w.B)*(w.v+w.B)/w.B := by
    rw [w.seat];unfold bridgeLine;dsimp;field_simp [h.posB.ne'];ring
  rw [he];exact div_pos (mul_pos (sub_pos.mpr h.hA) (add_pos h.v h.posB)) h.posB

theorem belowC (hy : x.2≤1/w.B) : 0<1-w.C*x.2 := by
  have hu := (lt_div_iff₀ h.hC).mp (hy.trans_lt (one_div_lt_one_div_of_lt h.hC h.hB))
  linarith only [hu]

theorem rising (hh : 0<w.phase) (hy : x.2<1/w.B) (he : w.splitLine x=0) : 0<w.deltaL x := by
  unfold deltaL;rw [w.flowQ,he,mul_zero,zero_mul,zero_add,zero_add]
  have hu := (lt_div_iff₀ h.posB).mp hy
  exact mul_pos hh (mul_pos (by linarith only [hu]) (h.belowC hy.le))

theorem derivL {z : ℝ→Plane} {a t : ℝ} (hz : HasDerivAt z (a • vel w.f (z t)) t) :
    HasDerivAt (w.splitLine ∘ z) (a*w.deltaL (z t)) t := by
  have hx : HasDerivAt (fun t=>(z t).1) (a*(vel w.f (z t)).1) t := hz.fst
  have hy : HasDerivAt (fun t=>(z t).2) (a*(vel w.f (z t)).2) t := hz.snd
  apply ((((hx.add_const w.B).add_const w.C).sub (hy.const_mul (w.B*w.C)))).congr_deriv
  rw [h.move];unfold deltaL excess;dsimp;ring

theorem gap_side (hc : Binest.Circle w.f p K) (hp : 0<w.phase) (hb : ∀x∈K,x.2<1/w.B)
    (hx : x∈K) : (0<w.splitLine p → 0<w.splitLine x) ∧ (w.splitLine p<0 → w.splitLine x<0) := by
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩ := hc.orbit
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := Collar.meet hc.around (v:=(w.B*w.C,1)) (by simp)
  have he : w.splitLine (z s)=w.splitLine p := by simp [wedge] at hs;unfold splitLine;linarith only [hs]
  obtain ⟨t,rfl⟩ := hx
  have hd (u : ℝ) : HasDerivAt (w.splitLine ∘ z) (w.deltaL (z u)) u := by
    have hu := hz u
    rw [field_eval] at hu
    simpa using h.derivL (a:=1) (t:=u) (z:=z) (by simpa using hu)
  have ha (u v : ℝ) (hh : 0≤w.splitLine (z u)) : 0<w.splitLine (z v) := by
    obtain ⟨b,hb',he⟩ := ht.exists_mem_Ioc hT v u
    rw [he]
    exact Ribbon.rise (u:=w.splitLine ∘ z) (continuous_iff_continuousAt.mpr fun u=>(hd u).continuousAt)
      (fun t he => (hd t).deriv.symm ▸ h.rising hp (hb _ (mem_range_self t)) he) hb'.1 hh
  exact ⟨fun hv=>ha s t (he.symm ▸ hv.le),fun hv=>lt_of_not_ge fun hu=>((ha t s hu).trans_eq he).not_gt hv⟩

theorem east_disk (hc : Binest.Circle w.f w.r K) (hx : x∈Binest.Disk w.r K) :
    x.2<0 ∧ 0<w.splitLine x := by
  obtain ⟨v,hv,t,ht,rfl⟩ := hx
  obtain ⟨hp,_,hh⟩ := h.east_need hc.orbit hc.around
  have hL := (h.gap_side hc hp (fun x hx=>(hh x hx).trans (one_div_pos.mpr h.posB)) hv).1 h.splitR
  have hr : w.r.2<0 := by rw [w.mark];exact div_neg_of_neg_of_pos (by norm_num) h.v
  rw [second_mix,split_mix]
  exact ⟨by linarith only [Drift.Good.mix (neg_pos.mpr hr) (neg_pos.mpr (hh _ hv)) ht],
    Drift.Good.mix h.splitR hL ht⟩

end Roots
end Chambers.Trine.Data