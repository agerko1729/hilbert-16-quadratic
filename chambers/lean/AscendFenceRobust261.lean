import AscendFencePull261
import AscendFenceExclusion261
import AscendWideObstacle261

/-! Two strict inequalities of the forcing coefficients
are stable under small changes of the incoming ordinate.
The comparison is uniform up to both ends of the graph. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open Ascend (Base base fit)
variable {p r : Params} (u : Flight r)

def errorE (p r : Params) (a : Plane) :=
  p.e-r.e+(r.A-p.A)*a.1+((2*r.q-1)*a.1+1-a.2)*(off p-off r)
def errorJ (p r : Params) (a : Plane) :=
  p.j-r.j+((1-p.A)*off p-(1-r.A)*off r)+r.q*(off p^2-off r^2)
    -(a.1+a.2)*(g p-g r)-(2*r.q*a.1+1-a.2)*(dip p-dip r)

include u in
theorem Flight.robust (hq : p.q=r.q) (hC : p.C=r.C) (hA : p.A=r.A)
    (he : r.e<p.e) (hj : r.j<p.j) :
    ∀ᶠ v in 𝓝 (Ascend.base p), Ascend.LargerSide (fit p v) → Nonempty (Fence (fit p v)) := by
  obtain ⟨M,_,hM⟩ := u.tangent_bound
  obtain ⟨B,_,hB⟩ := u.ratio_bound
  let S := Icc (-M) M ×ˢ Icc (-B) B
  have hr : ∀ᶠ v in 𝓝 (Ascend.base p), ∀ a∈S, 0<errorE (fit p v) r a ∧ 0<errorJ (fit p v) r a := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro a _
    have hg : g p=g r := by simp only [g,hq,hA]
    have ho : off p=off r := by simp only [off,hq,hA]
    have hl : dip p=dip r := by simp only [dip,hg,hq]
    have h₁ : 0<errorE (fit p (Ascend.base p)) r a := by
      rw [Ascend.original,errorE,ho,hA];linarith only [he]
    have h₂ : 0<errorJ (fit p (Ascend.base p)) r a := by
      rw [Ascend.original,errorJ,ho,hg,hl,hA];linarith only [hj]
    have hc : Continuous (fun z : Base × Plane => errorE (fit p z.1) r z.2) := by
      simp only [errorE,off,fit];fun_prop
    have hd : Continuous (fun z : Base × Plane => errorJ (fit p z.1) r z.2) := by
      simp only [errorJ,off,dip,g,fit];fun_prop
    exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds h₁)).and
      (hd.continuousAt.eventually_mem (Ioi_mem_nhds h₂))
  filter_upwards [hr] with v h hp
  apply u.guard hp hq hC
  intro y hy
  let a : Plane := (u.tangent y,u.ratioTerm y)
  obtain ⟨h₁,h₂⟩ := h a ⟨abs_le.mp (hM _ hy),abs_le.mp (hB _ hy)⟩
  have hd := excess_diff (p:=fit p v) hq hC (u.tangent y) (u.ratioTerm y) y
  have he' : u.ratioTerm y*Flight.run r (u.tangent y) y=res r (u.tangent y) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [he',sub_self,sub_zero] at hd
  exact sub_pos.mp (hd.symm ▸ add_pos (mul_pos h₁ hy) h₂)

end Chambers.Bautin.Sky

namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight Beyond)
variable {p r : Params} {m : Plane} {E : ℝ}

theorem Stack.recede (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β) (h : Beyond p r) :
    ¬Nonempty (Flight r) := by
  rintro ⟨u⟩
  exact s.no_front_fence hp hb (u.dominates hp h)

theorem Stack.protect (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β) (hn : p.field.cycles.encard=4)
    (h : Beyond p.flipped r.flipped) : ¬Nonempty (Flight r.flipped) := by
  rintro ⟨u⟩
  exact s.no_back_fence hp hb hn (u.dominates hp.mirror h)

def WideLast.Dual (h : WideLast p E) := ∀ n, (fit p (h.v n)).field.cycles.encard=4

theorem flip_cont (p : Params) (b : Base) (hb : 0<b.1) :
    ContinuousAt (fun u => base (fit p u).flipped) b := by
  simp only [base,fit,Params.flipped]
  fun_prop (disch:=positivity)

theorem WideLast.recede (h : WideLast p E) (hp : LargerSide p) {v : Base}
    (ha : v.1=h.u.1) (he : v.2.1<h.u.2.1) (hj : v.2.2<h.u.2.2) :
    ¬Nonempty (Flight (fit p v)) := by
  rintro ⟨u⟩
  have hd := u.robust (p:=h.chart) rfl rfl ha.symm he hj
  obtain ⟨n,hn⟩ := (h.fields.eventually hd).exists
  exact (h.nests n).no_front_fence (h.mirror n hp) (h.beta n) (hn (h.mirror n hp))

theorem WideLast.protect (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual) {v : Base}
    (ha : v.1=h.u.1) (he : h.u.2.1<v.2.1) (hj : v.2.2<h.u.2.2) :
    ¬Nonempty (Flight (fit p v).flipped) := by
  rintro ⟨u⟩
  have h₁ : (fit p v).flipped.e<h.chart.flipped.e := by
    change -v.2.1/v.1< -h.u.2.1/h.u.1
    rw [ha]
    exact div_lt_div_of_pos_right (neg_lt_neg he) h.range.pos
  have h₂ : (fit p v).flipped.j<h.chart.flipped.j := by
    change v.2.2/v.1^2<h.u.2.2/h.u.1^2
    rw [ha]
    exact div_lt_div_of_pos_right hj (sq_pos_of_pos h.range.pos)
  have hg := u.robust (p:=h.chart.flipped) rfl rfl (congrArg (fun t : ℝ => 1/t) ha.symm) h₁ h₂
  have ht := (flip_cont p h.u h.range.pos).tendsto.comp h.fields
  obtain ⟨n,hn⟩ := (ht.eventually hg).exists
  exact (h.nests n).no_back_fence (h.mirror n hp) (h.beta n) (hd n) (hn (h.mirror n hp).mirror)

end Chambers.Ascend
