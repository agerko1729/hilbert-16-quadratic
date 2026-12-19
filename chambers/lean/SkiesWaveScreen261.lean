import SkiesCoastHead261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Wheel Lift
variable {f g : Coeff} {K : Set Plane} {s t : ℝ} {z : ℝ→Space}
structure Screen (f g:Coeff) (K:Set Plane) where
  o:Plane→Plane
  J:Set Plane
  S:Set Plane
  opened:IsOpen J
  middle:0∈J
  zero:o 0=0
  cont:ContinuousOn o J
  compact:IsCompact S
  keeps:J∩o ⁻¹' inner K⊆S
  fits:S⊆J
  guard:Guard g K
  moving:∀p∈rim K,vel g p≠0
  turn:∀(z:ℝ→Space),Trajectory f z→∀t,0<(z t).2→affine (z t)∈S→ o (affine (z t))∈rim K →
    ∀ᶠu in 𝓝 t,DifferentiableAt ℝ (o ∘ affine ∘ z) u ∧ ContinuousAt (deriv (o ∘ affine ∘ z)) u ∧
      0≤wedge (vel g (o (affine (z u)))) (deriv (o ∘ affine ∘ z) u)
  gate:∀p∈S,p≠0→spin f p≤0→p.2≠0 ∧ (vel f p).2≠0

namespace Screen
variable (h:Screen f g K)
def inside:=h.J∩h.o ⁻¹' inner K
include h
theorem openIn:IsOpen h.inside:=h.cont.isOpen_inter_preimage h.opened (inner_open h.guard.finiteSize.isClosed)
theorem trap (hz:Trajectory f z) (hw:0<(z s).2) (hp:affine (z s)∈h.inside) (hst:s≤t):
    affine (z t)∈h.inside:=by
  by_contra ht
  let q := h.o ∘ affine ∘ z
  let T := Icc s t ∩ (affine ∘ z) ⁻¹' h.insideᶜ
  have hc := affine_cont hz hw
  have hT : IsCompact T := isCompact_Icc.inter_right (h.openIn.isClosed_compl.preimage hc)
  obtain ⟨v,⟨hv,he⟩,hm⟩ := hT.exists_isLeast ⟨t,⟨hst,le_rfl⟩,ht⟩
  have hs : s < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact he hp)
  have prior (u : ℝ) (hu : u ∈ Ico s v) : affine (z u)∈h.inside := by
    by_contra ht
    exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hv.2⟩,ht⟩)
  have hS:affine (z v)∈h.S:=by
    apply h.compact.isClosed.mem_of_tendsto ((hc.tendsto v).mono_left (nhdsWithin_le_nhds (s:=Iio v)))
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    exact h.keeps (prior u ⟨hu.1.le,hu.2⟩)
  have hJ:=h.fits hS
  have hq:ContinuousAt q v:=(h.cont.continuousAt (h.opened.mem_nhds hJ)).comp (f:=affine ∘ z) (x:=v) hc.continuousAt
  have hj:q v∈closure (inner K):=by
    apply isClosed_closure.mem_of_tendsto (hq.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio v)))
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    exact subset_closure (prior u ⟨hu.1.le,hu.2⟩).2
  have hd:=(h.guard.closure_cases hj).resolve_left (fun hp=>he ⟨hJ,hp⟩)
  have hn:=h.moving _ hd
  have hh:=h.turn z hz v (hz.height_pos hw _) hS hd
  obtain ⟨a,b,hab,h₁⟩:=mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨u,hu,hv⟩:=exists_between (max_lt hs hab.1)
  let B:Face:=⟨q v,h.guard.nonzero hd.1⟩
  apply B.no_touch (q:=q) h.guard.toRotor rfl ((h.guard.moving hd).resolve_right hn)
    (h.guard.through _ hd.1 hn) hv (fun y hy=>(prior y ⟨((le_max_left _ _).trans hu.le).trans hy.1,hy.2⟩).2)
    (hh.mono (fun _ h=>⟨h.1,h.2.1⟩))
  exact fun y hy=>(h₁ ⟨(le_max_right _ _).trans_lt (hu.trans_le hy.1),hy.2.trans_lt hab.2⟩).2.2

theorem launch (hf:Rotor f):∃z,Trajectory f z ∧ 0<(z 0).2 ∧ affine (z 0)∈h.inside ∧ 0<spin f (affine (z 0)):=by
  obtain ⟨v,hv,ha⟩:=has_root f
  have he:Continuous (fun r:ℝ=>r • v):=continuous_id.smul continuous_const
  have hm:0∈h.inside:=⟨h.middle,by change h.o 0∈inner K;rw [h.zero];exact h.guard.origin⟩
  have hh:∀ᶠ r:ℝ in 𝓝 0,r • v∈h.inside:=he.continuousAt.eventually_mem (h.openIn.mem_nhds (by simpa using hm))
  obtain ⟨r,hr,hj⟩ := (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0) |>.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  let p := r • v
  have hp : 0 < spin f p := by
    rw [show p=r • v from rfl,hf.scale,ha,mul_zero,add_zero]
    exact mul_pos (sq_pos_of_pos hr) (hf.rot _ hv)
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk p)
  have hw : 0 < (z 0).2 := by rw [hz]; exact up_pos _
  have he : affine (z 0) = p := by rw [hz,affine_up]
  have hm : Chambers.compact f (z 0) ≠ 0 := by
    intro ht
    have hv := (finite_zero hw.ne' ht).2
    rw [he] at hv
    exact spin_move hp hv
  exact ⟨z,hz'.trajectory hm,hw,by rwa [he],by rwa [he]⟩


theorem runs (hr:Rotor f) (hd:0<det f 0) (ht:0<tr f 0) (hf:(zeros f).Finite):
    ∃G,(field f).PeriodicOrbit G∧G⊆h.S:=by
  obtain ⟨z,hz,hw,hp,_⟩:=h.launch hr
  exact Transfer.compact_forces hr hf hd ht h.compact h.gate hz hw
    ((eventually_ge_atTop 0).mono (fun t ht=>h.keeps (h.trap hz hw hp ht)))
end Screen
end Chambers.Skies.Median.Coast.Wave