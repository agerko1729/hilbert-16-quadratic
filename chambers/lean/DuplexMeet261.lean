import DuplexMembers261
import DuplexLinks261

/-! The two secant approaches and the simultaneous-Hopf bridges
give two reproducible chambers in the same-source one-orbit row. -/
open Set
noncomputable section
namespace Chambers.Twin.Branch
open Chambers.Affine
variable {a : Pair} {e : ℝ} {b : Bool} {x y : Row}

theorem ready.of_branch (hj : JoinedIn U (reflect x) (a.form e)) (h : a.Rider e 1)
    (he : a.Solid e 1) (hi : angularTag (a.form e)=1) (hs : |a.β|<e)
    (ht : 0<a.β ∨ a.β<0 ∧ Hopf.first (a.form (-a.β)) (1,0)<0) :
    ∃ b,ready b x := by
  classical
  rcases ht with ht|⟨ht,hf⟩
  · obtain ⟨w,hw⟩ := h.follower he ht ((le_abs_self _).trans_lt hs)
    let b := decide (¬w.P<0)
    have hb : Binest.Data.Same w (Anchor.data b) := by
      refine ⟨iff_of_true (hw.angle.mp hi) (Anchor.pole b),?_⟩
      rw [Anchor.edge]
      simp [b]
    obtain ⟨z,hz,hh,hz'⟩ := Anchor.meets b
    have hv := Duplex.join_points hw.wall (Anchor.band b) hb one_ne_zero one_ne_zero
    exact ⟨b,a,e,z,hz,hh,hj,hw.journey.trans (hv.trans hz')⟩
  obtain ⟨z,hz,hsk,hp⟩ := active_first h he ht hi hf
  exact ⟨decide (0<z.2.2),a,e,z,hz,by simp,hj,hp⟩

theorem ready.joins (hx : ready b x) (hy : ready b y) : JoinedIn U x.val y.val := by
  obtain ⟨a,e,z,hz,hb,hx,h₁⟩ := hx
  obtain ⟨c,t,u,hu,hb',hy,h₂⟩ := hy
  have hh := bridge hz hu (hb.trans hb'.symm)
  have hv := TraceWall.joins (h₁.trans (hh.trans h₂.symm)) hx.target_mem hy.target_mem
  have hj := hx.trans (hv.trans hy.symm)
  have hg := orient_joined (false,true) hj
  change JoinedIn U (reflect (reflect x)) (reflect (reflect y)) at hg
  rwa [reflect_twice,reflect_twice] at hg

theorem ready.component (hx : ready b x) (hy : ready b y) : ConnectedComponents.mk x=ConnectedComponents.mk y :=
  SecWeak.row_component (hx.joins hy)

def covered : Set (CenteredComponents 1 equalCounts) :=
  {z | ∃ (b : Bool) (x : Row),ready b x ∧ ConnectedComponents.mk x=z}
def all : Set (CenteredComponents 1 equalCounts) :=
  {z | ∃ x : Row,profile x=(1,2,2,0) ∧ sizes x 0=(1,1) ∧ ConnectedComponents.mk x=z}

theorem exact_covered : covered.encard=2 ∧ covered⊆all := by
  obtain ⟨x,hx,hr⟩ := example_both true
  obtain ⟨y,hy,ht⟩ := example_both false
  have hj : covered={ConnectedComponents.mk x,ConnectedComponents.mk y} := by
    ext z
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨b,u,hu,rfl⟩
      cases b
      · exact .inr (hu.component ht)
      exact .inl (hu.component hr)
    rintro (rfl|rfl)
    · exact ⟨true,x,hr,rfl⟩
    exact ⟨false,y,ht,rfl⟩
  rw [hj]
  exact ⟨encard_pair (separated hx hy),pair_subset ⟨x,hx.1,hx.2.1,rfl⟩ ⟨y,hy.1,hy.2.1,rfl⟩⟩

theorem two_lower : 2≤all.encard := exact_covered.1.ge.trans (encard_mono exact_covered.2)
end Chambers.Twin.Branch