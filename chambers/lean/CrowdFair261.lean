import CrowdNeutral261
import TraceLift261

/-! Uniform access to ordinary Hopf walls in the full sector,
with one or both marked traces zero. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Tests (Clean)
variable {f : Coeff} {p : Raw} {m n : Plane} {r : ℝ}

theorem scaled (hr : r≠0) (hs : SimpleZeros f) : SimpleZeros (r • f) := by
  intro m he
  rw [vel,smul_hom,smul_eq_zero] at he
  rw [smul_det]
  exact mul_ne_zero (pow_ne_zero _ hr) (hs _ (he.resolve_left hr))
theorem simple_opp (hs : SimpleZeros p.make) : SimpleZeros (opp p).make :=
  Wheel.simple_push (opp_frame p) (scaled (by norm_num) hs)

theorem clean (h : condition p) (hs : SimpleZeros p.make)
    (hz : vel p.make m=0) (hy : 0<m.2) (hd : 0<det p.make m) : Clean (field p.make) m := by
  have hx : 0<p.N := mul_pos (mul_pos h.2.1 (by linarith only [h.1.lo])) h.1.offset
  obtain ⟨w⟩ := Tests.roots hx
  have a := Ascend.push_model w
  have ha := Wheel.simple_push a (scaled w.change.nz hs)
  have hb : 0<w.params.field.det (w.change.map m) := by
    rw [←Ascend.mat,←Ascend.model_field,field_det,(a.eigenvalues _).2,smul_det]
    exact mul_pos (sq_pos_of_ne_zero w.change.nz) hd
  apply Clean.unscale w.change.nz
  apply Clean.unpush a
  rw [Ascend.mat,Ascend.model_field]
  rw [←field_eval,Tests.spec] at hz
  exact normalized_clean (bay h.1 h.2.1 w) (h.2.2.model w) ha (w.change.equilibrium hz)
    (Tests.Roots.mot w hy) hb

theorem low_clean (h : condition p) (hs : SimpleZeros p.make)
    (hz : vel p.make m=0) (hy : m.2<0) (hd : 0<det p.make m) : Clean (field p.make) m := by
  apply Clean.unscale (show (-1:ℝ)≠0 by norm_num)
  apply Clean.unpush (opp_frame p)
  rw [show act (-Id2) m+0= -m by ext <;> simp [act,Id2]]
  exact clean h.opp (simple_opp hs) (by rwa [opp_vel]) (neg_pos.mpr hy) (by rwa [opp_det])

theorem first_opp (ht : tr p.make m=0) (hd : 0<det p.make m) (hy : m.2 ≠ 0) :
    Hopf.first (opp p).make (-m) = -Hopf.first p.make m := by
  have he : opp p=Tests.right (Tests.down p) := by cases p;simp [opp,Tests.right,Tests.down]
  rw [he,show -m=Tests.X (Tests.Y m) by rfl,Tests.right_first
    ((Tests.down_trace p m).trans ht) (by rwa [Tests.down_det]) (neg_ne_zero.mpr hy),
    Tests.down_first ht hd hy]

theorem low_first (h : condition p) (hs : SimpleZeros p.make) (hz : vel p.make m=0)
    (hy : m.2<0) (ht : tr p.make m=0) (hd : 0<det p.make m) : 0<Hopf.first p.make m := by
  have hh := negative_first h.opp (simple_opp hs) (m:= -m) (by rwa [opp_vel])
    (neg_pos.mpr hy) (by simp [ht]) (by rwa [opp_det])
  rwa [first_opp ht hd hy.ne,neg_lt_zero] at hh

theorem fair (h : condition p) (hs : SimpleZeros p.make) (he : ¬circuit p.make) :
    TraceWall.Fair p.make := by
  have hn (z : Plane) (hz : vel p.make z=0) : z.2≠0 := by
    intro hx
    have hu := congrArg Prod.snd hz
    simp [vel,hom,Raw.make,hx] at hu
    exact h.1.offset.ne' hu
  refine TraceWall.fair hs h.1.infinity ?_ he ?_
  · intro hf
    obtain ⟨G,P,r,hP,hd⟩ := (Return.neutral_iff_return _).mp hf
    obtain ⟨z,⟨hz,hd'⟩,hu,_⟩ := FourCycles.periodic_orbit_mark hP.1
    rw [field_eval] at hz
    rw [field_trace,field_det] at hd'
    have hv : 0<det p.make z := by linarith only [sq_nonneg (tr p.make z),hd']
    rcases lt_or_gt_of_ne (hn _ hz) with hy|hy
    · exact low_clean h hs hz hy hv _ hu _ _ hP hd
    exact clean h hs hz hy hv _ hu _ _ hP hd
  intro z hz
  rcases lt_or_gt_of_ne (hn _ hz.1) with hy|hy
  · exact (low_first h hs hz.1 hy hz.2.2 hz.2.1).ne'
  exact (negative_first h hs hz.1 hy hz.2.2 hz.2.1).ne

theorem Both.paired (h : Both p m n) {d e : ℝ} (hd : d≠0) (he : e≠0)
    (ha : 0≤d*tr p.make m) (hb : 0≤e*tr p.make n) :
    (p.make,m,n)∈TraceWall.locus d e :=
  ⟨h.simple,h.toOval.infinity,fair h.good h.simple h.free,
    ⟨h.top.zero,ha,h.top.det,hd⟩,⟨h.bot.zero,hb,h.bot.det,he⟩,
    h.ne.symm,fun z hz => h.focus hz.1 (by rw [hz.2.2];linarith only [hz.2.1])⟩

theorem Both.point (h : Both p m n) : (p.make,m,n)∈TraceWall.locus 1 (-1) :=
  h.paired one_ne_zero (by norm_num) (by simpa using h.trace.1) (by simpa using h.trace.2)
end Chambers.Fence.Crowd
