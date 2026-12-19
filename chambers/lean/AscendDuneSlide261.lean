import AscendDuneFrame261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


namespace Site
variable (u : Site)
def fix (m : Plane) (c : Plane) : Site :=
  (u.1,(u.e+(u.a-c.1)/m.1,u.l+(u.b-c.2)/m.2),c)
theorem same : u.fix m u.2.2=u := by simp [fix,e,l,a,b]
theorem at_mark (c : Plane) (hx : m.1≠0) (hy : m.2≠0) :
    vel (u.fix m c).emit m=vel u.emit m := by
  rw [eval,eval]
  ext <;> dsimp [fix,M,N,e,l,a,b] <;> field_simp <;> ring
@[fun_prop] theorem emit_cont : Continuous emit := by
  apply continuous_pi;intro i;fin_cases i <;> simp [emit,M,N,e,l,a,b] <;> fun_prop
theorem edited (m : Plane) : Continuous (fun c => (u.fix m c).emit) := by unfold fix;fun_prop
end Site
variable {u : Site}

theorem Ready.near (h : Ready n u m) (hn : n≠0) :
    ∀ᶠ c in 𝓝 u.2.2,Ready n (u.fix m c) m ∧ JoinedIn U u.emit (u.fix m c).emit := by
  have hm := h.low.1
  have hv := h.active
  have he : Tendsto (fun c => (u.fix m c).emit) (𝓝 u.2.2) (𝓝 u.emit) := by
    simpa [Site.same] using (u.edited m).tendsto u.2.2
  have ht : Continuous (fun f=>tr f m) := by unfold tr;fun_prop
  have hb := (Capture.upper u.emit hm.reg).mark hm.reg hm.zero
  filter_upwards [he.eventually (Duet.Hyper.near_join hm.reg),
    ((ht.tendsto _).comp he).eventually (Ioi_mem_nhds hm.warm),(he.prodMk_nhds tendsto_const_nhds).eventually hb]
    with c hj ht hc
  have hz := (u.at_mark c hv.1.ne' hv.2.ne).trans hm.zero
  have hs := (hc hz).trans hm.size
  have he : occupied (u.fix m c).emit m := occupied_iff.mpr (by rw [hs];change (↑n:ℕ∞)≠0; exact_mod_cast hn)
  have hh := CW.of_focus (occupied_focus he).2 (by rw [Site.jacobian];exact mul_pos (zero_lt_one.trans h.hor) hv.1)
  exact ⟨⟨⟨h.hor,h.ver⟩,Duets.OneEach.same_pure h.pure hj,⟨hz,ht,hj.target_mem,hs⟩,hh⟩,hj⟩

theorem generic (h : x∈Last.sector n 2 0) (hn : n≠0) :
    ∃u m,Ready n u m ∧ JoinedIn U x.val u.emit ∧ u.a≠0 ∧ u.b≠0 := by
  obtain ⟨u,m,hu,hj⟩ := axes h
  have hh : Dense (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := (dense_compl_singleton (0:ℝ)).prod (dense_compl_singleton (0:ℝ))
  obtain ⟨c,hc,hg⟩ := mem_closure_iff_nhds.mp (hh u.2.2) _ (hu.near hn)
  exact ⟨_,_,hc.1,hj.trans hc.2,hg.1,hg.2⟩
end Chambers.Ascend.Dune
