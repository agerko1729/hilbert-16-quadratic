import SkiesMiddleDouble261
import LastTypes261

/-! The three remaining double-nest cases, after moving
off the equal-test locus within the regular complement. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w z : Data} {x y : Family} {n : ℕ}

structure Hub (n : ℕ) (w : Data) : Prop where
  h : w.Roots
  reg : w.f∈U
  size : sizes w.f w.q=((n:ℕ∞),(n:ℕ∞))
def Pilot (n : ℕ) (x : Family) (w : Data) :=
  Hub n w ∧ ∃i,JoinedIn U (orient i x.val) w.f
theorem Pilot.join (h : Pilot n x w) (g : Pilot n y z) (hh : JoinedIn U w.f z.f) :
    ConnectedComponents.mk x=ConnectedComponents.mk y :=
  same ((h.2.choose_spec.trans hh).trans g.2.choose_spec.symm)
theorem Pilot.next (h : Pilot n x w) (g : Hub n z) (hh : JoinedIn U w.f z.f) : Pilot n x z :=
  ⟨g,_,h.2.choose_spec.trans hh⟩
theorem pilot (h : Middle x) (hg : x∈Last.sector n 3 1) : ∃w,Pilot n x w := by
  obtain ⟨i,w,hh⟩ := h
  exact ⟨_,⟨hh.roots,hh.regular,hh.size.trans hg.2.2⟩,i,hh.joined⟩
namespace Hub
variable (h : Hub n w)
include h
theorem turns (hn : 0<n) : Turns w := by
  have hp : (sizes w.f w.q).2≠0 := by rw [h.size];change (n:ℕ∞)≠0;exact_mod_cast hn.ne'
  exact (occupied_focus (occupied_iff.mpr hp)).2
theorem trace : tr w.f w.q≠0 := trace_ne_zero h.reg _ h.h.marked.2.1.1 h.h.marked.2.1.2
theorem wake (hn : 0<n) : Wake w := by
  have hp : (sizes w.f w.q).2≠0 := by rw [h.size];change (n:ℕ∞)≠0;exact_mod_cast hn.ne'
  obtain ⟨G,hG⟩ := occupied_iff.mpr hp
  exact ⟨G,hG.1.1,hG.2.2,h.h.zn.2.1⟩
theorem via (g : z.Roots) (hv : Turns z) (hh : JoinedIn U w.f z.f) : Hub n z := by
  have hc := (count_eq hh).symm.trans (congrArg Prod.fst h.size)
  have he : (field z.f).nest z.q=(field z.f).cycles := by
    ext G
    exact ⟨fun hG=>hG.1,fun hG=>⟨hG,(field_eval _ _).trans g.zn.2.1,wraps g hv G hG.1⟩⟩
  refine ⟨g,hh.target_mem,?_⟩
  rw [sizes,he,hc]
theorem kept {F : ℝ→Data} {t : ℝ} (hn : 0<n) (hh : Data.Smooth F t) (he : F t=w) :
    ∀ᶠ u in 𝓝 t,(F u).Roots→Hub n (F u) ∧ JoinedIn U w.f (F u).f ∧
      0<tr w.f w.q*tr (F u).f (F u).q := by
  subst w
  have hg : ContinuousAt (fun u=>(F u).f) t := (hh.ct h.h).fst
  have hm := smooth_q hh h.h
  have ht : ContinuousAt (fun u=>tr (F u).f (F u).q) t :=
    (show Continuous (fun q : Coeff × Plane=>tr q.1 q.2) by unfold tr;fun_prop).continuousAt.comp
      (f:=fun u=>((F u).f,(F u).q)) (hg.prodMk hm)
  have hd : ContinuousAt (fun u=>det (F u).f (F u).q) t :=
    (show Continuous (fun q : Coeff × Plane=>det q.1 q.2) by unfold det;fun_prop).continuousAt.comp
      (f:=fun u=>((F u).f,(F u).q)) (hg.prodMk hm)

  have hp := (continuousAt_const.mul ht).eventually_const_lt (mul_self_pos.mpr h.trace)
  filter_upwards [hp,(ht.pow 2).eventually_lt (continuousAt_const.mul hd) (h.turns hn),
    hg.eventually (joined_close h.reg)] with u hp hf hj hr
  exact ⟨h.via hr hf hj,hj,hp⟩
theorem tilted (hn : 0<n) (ht : 0≤test w) :
    ∃z,Hub n z ∧ JoinedIn U w.f z.f ∧ 0<tr w.f w.q*tr z.f z.q ∧ 0<test z := by
  let F := fun c:ℝ=>{w with C:=c}
  have hh : Data.Smooth F w.C := by constructor <;> unfold F <;> fun_prop
  have hp : ∀ᶠ c in 𝓝[>] w.C,c∈Ioo w.C w.B := Ioo_mem_nhdsGT h.h.hB
  obtain ⟨c,hc,he⟩ := (hp.and ((h.kept hn hh rfl).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hv,hj,ht'⟩ := he ⟨h.h.k,h.h.hA,hc.2,h.h.hC.trans hc.1,h.h.v⟩
  refine ⟨_,hv,hj,ht',?_⟩
  change 0<w.k*c-(w.k-1)*w.B
  unfold test at ht;linarith only [ht,mul_lt_mul_of_pos_left hc.1 h.h.posK]
end Hub

theorem Hub.double (h : Hub 2 w) (hu : 0<test w) : Double w := by
  have hp : 1<(sizes w.f w.q).2 := by rw [h.size];norm_num
  rcases lt_or_gt_of_ne h.trace with ht|ht
  · exact (hp.not_ge (encard_le_one_iff_subsingleton.mpr (strong_sink h.h ht hu.le).1)).elim
  exact Double.of_count h.h ht hu hp

theorem pop {n:ℕ} (h : x∈Last.sector n 3 1) : Pop x := by
  obtain ⟨k,l,hk,hl,he⟩ := Last.profile_of h
  exact Pop.from_profile x.2.1 he hl
def Backing (n:ℕ) (s:ℝ) (w:Data) := Hub n w ∧ test w<0 ∧ 0<s*tr w.f w.q
def Route (n:ℕ) (G:Data→Prop) : Set Family := {x|∃w,Pilot n x w ∧ G w}
def Bridges (G : Data→Prop) := ∀w z,G w→G z→JoinedIn U w.f z.f
theorem Bridges.bound {G:Data→Prop} (h : Bridges G) : (ConnectedComponents.mk '' Route n G).encard≤1 := by
  apply encard_le_one_iff_subsingleton.mpr
  rintro _ ⟨x,⟨w,hx,hw⟩,rfl⟩ _ ⟨y,⟨z,hy,hz⟩,rfl⟩
  exact hx.join hy (h w z hw hz)
theorem double_routes (h : x∈Last.sector 2 3 1) :
    x∈Route 2 Double ∪ Route 2 (Backing 2 1) ∪ Route 2 (Backing 2 (-1)) := by
  have hm := (pop h).multiple (by rw [h.2.2];norm_num)
  obtain ⟨w,hw⟩ := pilot hm h
  rcases le_or_gt 0 (test w) with hu|hu
  · obtain ⟨z,hz,hj,_,hg⟩ := hw.1.tilted (by norm_num) hu
    exact .inl (.inl ⟨z,hw.next hz hj,hz.double hg⟩)
  rcases lt_or_gt_of_ne hw.1.trace with hp|hp
  · exact .inr ⟨w,hw,hw.1,hu,by simpa using hp⟩
  exact .inl (.inr ⟨w,hw,hw.1,hu,by simpa using hp⟩)
theorem doubles_bound (hs : Bridges (Backing 2 1)) (ht : Bridges (Backing 2 (-1))) : Last.tally 2 3 1≤3 := by
  have hc : Bridges Double := fun _ _ h k=>h.linked k
  have hh := encard_mono (image_mono (f:=ConnectedComponents.mk) (show Last.sector 2 3 1⊆_ from fun _ h=>double_routes h))
  rw [image_union,image_union] at hh
  exact hh.trans ((encard_union_le _ _).trans ((add_le_add ((encard_union_le _ _).trans
    (add_le_add hc.bound hs.bound)) ht.bound).trans (by norm_num)))
end Chambers.Skies.Median