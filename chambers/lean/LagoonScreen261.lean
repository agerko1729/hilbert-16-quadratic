import LagoonSite261

/-! Only the saddle chosen by the sign of the secant is
    visible to any invariant radial graph. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Site
open Lagoon (Sec swirl)
variable {a:Sheet} {r i:ℝ} (h:a.Site r i)
include h
theorem positive_swirl (p:Plane) (hp:vel (a.F 0) p=0) (hn:p≠0) (hr:p≠point r):
    0<swirl (a.F 0) (point r) p:=by
  have hh:=h.good.root hp
  have he:=(a.read hp).2.symm
  obtain ⟨hu,hv,hw,hj,hi,hm⟩:=h.rates
  have hy:0<a.w:=hu.trans hw
  simp only [h.poles,mem_insert_iff,mem_singleton_iff] at hh
  rcases hh with hh|hh|hh|hh <;>rw [hh] at he
  · exact (hn (by rw [he];ext <;>simp [point])).elim
  · exact (hr he).elim
  · rw [he,a.wake (t:=a.w) (by simp [h.poles]) (by simp [h.poles]) hu.ne' hv.ne' h.coefs.1 h.coefs.2]
    refine mul_pos (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hi) (mul_pos hu hv).ne')) ?_
    rcases h.side with ⟨rfl,rfl,hσ⟩|⟨rfl,rfl,hσ⟩
    · rw [gust_symm,gust0];exact mul_pos (sub_pos.mpr h.good.sorted.1) hσ
    rw [gust0];exact mul_pos_of_neg_of_neg (sub_neg.mpr h.good.sorted.1) hσ
  have hk:a.gust r a.w<0:=by
    rcases h.side with ⟨rfl,rfl,hσ⟩|⟨rfl,rfl,hσ⟩
    · have hl:=a.gust_le h.good.1 hu (h.pos.2.2.trans hw)
      exact hl.trans (by unfold gust;linarith only [h.pos.2.2])
    exact (a.gust_le h.good.1 hu hj).trans (a.gust0.trans_lt hσ)
  rw [he,a.wake (t:=i) (by simp [h.poles]) (by simp [h.poles]) hu.ne' hy.ne'
    (by rw [h.coefs.1];ring) (by rw [h.coefs.2];ring)]
  exact mul_pos (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hw.ne) (mul_pos hu hy).ne'))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hw) hk)
theorem screen:Lagoon.Screen (a.arm r).model:=by
  refine ⟨h.index,Lagoon.regular h.push (h.good.hl 0),?_⟩
  intro p hp hn hr
  have hs:=h.positive_swirl _ (Lagoon.forward h.push hp)
    (fun e=>hn (Lagoon.inj h.push (e.trans (act_zero _).symm))) (fun e=>hr (Lagoon.inj h.push (e.trans h.live.peg.symm)))
  have he:vel (a.arm r).model.W (1,0)=0:=(SecWeak.other ..).1
  have hk:=Lagoon.sees h.push he hp
  rw [h.live.peg] at hk
  exact pos_of_mul_pos_right (hs.trans_eq hk) (mul_pos h.live.direct h.good.frequency).le
theorem sectorial:Cut.Sectorial (a.arm r).model:=h.screen.sectorial
end Sheet.Site
end Chambers.Sct.Inlet
