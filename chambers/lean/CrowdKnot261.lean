import CrowdHomoclinic261
import CrowdEdges261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {s m : Plane}

theorem line_free (hi : ¬badInfinity p.make) (ha : angularTag p.make=1) (hs : SimpleZeros p.make)
    (hu : Full p.make) (hg : p.g=0) (hy : s.2=0) (hd : det p.make s<0)
    (hx : ∀ z,vel p.make z=0 → det p.make z<0 → z=s) : ¬circuit p.make := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hh : N.Interior := by
    by_contra he
    obtain ⟨a,b,_,hh,_⟩ := N.polar_zeros hi hs ha he
    exact hu a b (fun z hz=>by change z∈zeros p.make at hz;rwa [hh] at hz)
  have knot (a : Space) (ha : a∈N.knots) : affine a=s := by
    have he := (hh _ (N.knot_mem ha)).ne'
    have hv := N.isSaddle ha
    exact hx _ (finite_zero he hv.2.1).2 (hv.2.2.resolve_right fun h=>he h.1).2
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨b,z,hz⟩ := N.leaves ha
  have he : s.1≠0 := by intro he;simp [det,Raw.make,hy,he] at hd
  apply on_axis hg hy he hz.orbit (fun t=>hh _ (N.track_mem hz t))
  · rw [←knot _ ha]
    exact (Ridge.affine_cont (hh _ (N.knot_mem ha))).tendsto.comp hz.start
  rw [←knot _ hz.right]
  exact (Ridge.affine_cont (hh _ (N.knot_mem hz.right))).tendsto.comp hz.stop

theorem axis_trace (hg : p.g=0) (hz : vel p.make m=0) (hy : m.2≠0) : tr p.make m=p.d+p.B*m.2 := by
  have he : m.1=0 := (mul_eq_zero.mp (by simpa [Raw.make,hg] using (rectangular p).xy hz)).resolve_right hy
  simp [tr,Raw.make,he]

theorem line_damping (hg : p.g=0) (ha : Tests.At p.make m) (hy : 0<m.2) :
    ∃ y>0,p.d+p.B*y=0 := by
  rcases ha.showUp with he|he
  · rw [field_trace,axis_trace hg ha.zero hy.ne'] at he
    exact ⟨m.2,hy,he⟩
  obtain ⟨G,hG,hs⟩ := he
  have hu := ((side hG hs).resolve_right (fun h=>hy.not_gt h.1)).2
  rw [Tests.spec] at hG
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩ := hG
  let L : FourCycles.Loop (Tests.chart p).field := ⟨z,hz,hn,T,hT,hper⟩
  obtain ⟨s,he⟩ := FourCycles.Perko.Chart.damping_zero L
  change p.d+p.B*(z s).2-(1+2*p.q)*p.g/(z s).2=0 at he
  exact ⟨(z s).2,hu _ (mem_range_self _),by simpa [hg] using he⟩

theorem line_nonzero (hg : p.g=0) (ha : Tests.At p.make m) (hy : 0<m.2) (ht : tr p.make m≠0) : p.B≠0 := by
  obtain ⟨y,_,he⟩ := line_damping hg ha hy
  rw [axis_trace hg ha.zero hy.ne'] at ht
  intro hh;rw [hh,zero_mul] at ht he
  exact ht he

theorem line_no_bottom (hg : p.g=0) (ha : Tests.At p.make m) (hy : 0<m.2) (hb : p.B≠0)
    (hs : s.2<0) : ¬Tests.At p.make s := by
  intro hv
  obtain ⟨y,hu,he⟩ := line_damping hg ha hy
  have hs' : 0<(Tests.Y s).2 := neg_pos.mpr hs
  obtain ⟨z,hv,hz⟩ := line_damping (p:=Tests.down p) (by simp [Tests.down,hg]) hv.lower hs'
  change p.d + -p.B*z=0 at hz
  exact mul_ne_zero hb (add_pos hu hv).ne' (by linarith only [hz,he] : p.B*(y+z)=0)
end Chambers.Fence.Crowd
