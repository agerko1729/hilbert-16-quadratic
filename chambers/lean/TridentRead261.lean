import TridentLeaf261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident.Edge
open Wheel
open Wheel.Hyperbola (vertical axes)
variable {f:Coeff} {K:Set Plane} {m d e:ℝ}

namespace Boundary
variable {h:Boundary f K m} (hs:h.deep) (he:e^2=1) {y:ℝ}
def read (y:ℝ):Plane:=if hy:y∈Ioc 0 h.cap then (h.existsAt he hs hy).choose else 0
theorem read_spec (hy:y∈Ioc 0 h.cap):read hs he y∈leaf K e ∧ (read hs he y).2=y-m:=by
  rw [read,dite_eq_left hy];exact (h.existsAt he hs hy).choose_spec
theorem read_eq (hy:y∈Ioc 0 h.cap) {z:Plane} (hz:z∈leaf K e) (hh:z.2=y-m):
    read hs he y=z:= by
  have hp:=read_spec hs he hy
  exact h.unique he hz hp.1 (hp.2.trans hh.symm) (by linarith only [hh,hy.1])
theorem read_cont:ContinuousOn (read hs he) (Ioc 0 h.cap):=by
  intro t ht V hv
  let S:=leaf K e∩(interior V)ᶜ
  let a (p:Plane):=m+p.2
  have hc:IsClosed (a '' S):=(((h.compact e).inter_right isOpen_interior.isClosed_compl).image
    (continuous_const.add continuous_snd)).isClosed
  have hn:t∉a '' S:=by
    rintro ⟨p,⟨hp,hn⟩,heq⟩
    change m+p.2=t at heq
    rw [←read_eq hs he ht hp (by linarith only [heq])] at hn
    exact hn (mem_interior_iff_mem_nhds.mpr hv)
  have hh:∀ᶠ u in 𝓝[Ioc 0 h.cap] t,u∉a '' S:=mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn)
  change ∀ᶠ y in 𝓝[Ioc 0 h.cap] t, read hs he y ∈ V
  filter_upwards [hh,self_mem_nhdsWithin] with u hu ht
  obtain ⟨hr,h₀⟩:=read_spec hs he ht
  apply interior_subset
  by_contra hj
  exact hu ⟨_,⟨hr,hj⟩,by unfold a;linarith only [h₀]⟩
theorem stop:(read hs he h.cap).1=0:=by
  let z:Plane:=(0,1*h.tip (d:=1) (by norm_num))
  have hz:z∈leaf K e:=⟨h.tip_mem _,by simp [z]⟩
  rw [read_eq hs he ⟨h.pos.trans h.cap_above,le_rfl⟩ hz (by simp [z,cap])]
theorem signed (hy:y∈Ioo 0 h.cap):0<e*(read hs he y).1:=by
  let p:=read hs he y
  obtain ⟨⟨hp,hx⟩,ht⟩:=read_spec hs he (Ioo_subset_Ioc_self hy)
  have he':e≠0:=by intro hz;simp [hz] at he
  apply lt_of_le_of_ne hx
  intro h₀
  have hz:p.1=0:=(mul_eq_zero.mp h₀.symm).resolve_left he'
  have hh (d:ℝ) (u:d^2=1) (hv:0<d*p.2):d*p.2=h.tip u:=by
    obtain ⟨t,_,hr,ha⟩:=h.represent u he hp hx hv
    rw [h.value] at ha
    have hl:e*t*h.R u e t=0:=(congrArg Prod.fst ha).trans hz
    have hi:t=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right (h.rp u e t).ne')).resolve_left he'
    rwa [eq_comm,hi,h.beginR] at hr
  change p.2=y-m at ht
  rcases lt_trichotomy p.2 0 with hv|hv|hv
  · have hl:=hh (-1) (by norm_num) (by linarith)
    unfold deep at hs
    linarith only [hl,hs,ht,hy.1]
  · exact h.toGuard.nonzero hp.1 (Prod.ext hz hv)
  have hl:=hh 1 (by norm_num) (by simpa)
  unfold cap at hy
  linarith only [hl,hy.2,ht]
end Boundary
end Chambers.Trident.Edge